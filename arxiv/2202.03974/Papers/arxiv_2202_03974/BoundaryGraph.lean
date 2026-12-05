module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v1), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03974.UniqueOptimal

/-!
# Rainbow Differential Privacy: Boundary Rainbow Graph and Reduction to Line Graphs

This module formalizes Definition 6, structural properties of the
boundary rainbow graph, Theorem 3, and the reduction of finite
constant-rainbow regions to $(n, c)$-line graphs (`SimpleGraph.pathGraph n`) from *Rainbow
Differential Privacy* (`arXiv:2202.03974v1`).

## Main declarations

- `Papers.arxiv_2202_03974.boundaryMorphismFun`,
  `Papers.arxiv_2202_03974.BoundaryVertex`,
  `Papers.arxiv_2202_03974.boundaryGraph`,
  `Papers.arxiv_2202_03974.boundaryPref`,
  `Papers.arxiv_2202_03974.boundaryMorphism`: the boundary rainbow graph $(D_\partial,
  \sim_\partial, f_\partial)$ and rainbow-preserving weak graph morphism $g_\partial$.
- `Papers.arxiv_2202_03974.mem_regionBoundary_boundaryGraph_iff`,
  `Papers.arxiv_2202_03974.boundaryGraph_same_rainbow_adj_iff`,
  `Papers.arxiv_2202_03974.boundaryGraph_ne_rainbow_adj_zero`,
  `Papers.arxiv_2202_03974.boundaryDist_boundaryGraph`: structural characterization showing each
  rainbow region of `boundaryGraph` has line adjacency and boundary at distance $0$.
- `Papers.arxiv_2202_03974.pullback_isGreatestMechanism_of_boundaryGraph`,
  `Papers.arxiv_2202_03974.pullback_optimal_of_boundaryGraph`: Theorem 3, pulling back an
  optimal $\varepsilon$-DP mechanism on `boundaryGraph` yields the unique optimal boundary
  homogeneous $\varepsilon$-DP mechanism on $(G, f)$.
- `Papers.arxiv_2202_03974.boundaryRegionIsoPathGraph`,
  `Papers.arxiv_2202_03974.boundaryGraph_optimal_eq_lineMechanism_of_iso`,
  `Papers.arxiv_2202_03974.exists_pathGraph_iso_and_optimal_eq_of_finite`: isomorphism of each
  finite $c$-region of `boundaryGraph` with `SimpleGraph.pathGraph n` and agreement of optimal
  mechanisms.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v1`):

- Section 3 (`Optimal Rainbow Differential Privacy`):
  - : `boundaryMorphismFun`, `BoundaryVertex`, `boundaryGraph`,
    `boundaryPref`, `boundaryMorphism`, `isRainbowPreserving_boundaryMorphism`.
  - : `pullback_isGreatestMechanism_of_boundaryGraph`,
    `pullback_optimal_of_boundaryGraph`, `pullback_optimal_isBoundaryHomogeneous_of_boundaryGraph`.
  - Line-graph reduction on finite regions: `boundaryRegionIsoPathGraph`,
    `boundaryGraph_optimal_eq_lineMechanism_of_iso`,
    `exists_pathGraph_iso_and_optimal_eq_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section BoundaryRainbowGraph

variable {D V : Type*} [Fintype V]

/-- Underlying map $g_\partial(d) = (f(d), \dist(d, \partial C))$ of the boundary morphism. -/
noncomputable def boundaryMorphismFun (G : SimpleGraph D) (f : D → Rainbow V) (d : D) :
    Rainbow V × ℕ :=
  (f d, boundaryDist G f d)

@[simp]
lemma boundaryMorphismFun_apply (G : SimpleGraph D) (f : D → Rainbow V) (d : D) :
    boundaryMorphismFun G f d = (f d, boundaryDist G f d) := by rfl

/-- Vertex set $D_\partial = g_\partial(D)$ of the boundary rainbow graph. -/
abbrev BoundaryVertex (G : SimpleGraph D) (f : D → Rainbow V) : Type _ :=
  {p : Rainbow V × ℕ // p ∈ Set.range (boundaryMorphismFun G f)}

/-- Adjacency graph on $D_\partial$: distinct image vertices
$u, v \in D_\partial$ are adjacent if and only if some preimage datasets
$d_1 \in g_\partial^{-1}(u)$ and $d_2 \in g_\partial^{-1}(v)$ are adjacent in $G$. -/
def boundaryGraph (G : SimpleGraph D) (f : D → Rainbow V) : SimpleGraph (BoundaryVertex G f) where
  Adj u v := u ≠ v ∧ ∃ d₁ d₂ : D,
    G.Adj d₁ d₂ ∧ boundaryMorphismFun G f d₁ = u.1 ∧ boundaryMorphismFun G f d₂ = v.1
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, let ⟨d₁, d₂, hadj, h1, h2⟩ := h.2; ⟨d₂, d₁, hadj.symm, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma boundaryGraph_adj (G : SimpleGraph D) (f : D → Rainbow V) {u v : BoundaryVertex G f} :
    (boundaryGraph G f).Adj u v ↔ u ≠ v ∧ ∃ d₁ d₂ : D,
      G.Adj d₁ d₂ ∧ boundaryMorphismFun G f d₁ = u.1 ∧ boundaryMorphismFun G f d₂ = v.1 :=
  Iff.rfl

/-- Preference function $f_\partial = f \circ g_\partial^{-1}$ on `BoundaryVertex G f`, extracting
the rainbow coordinate of $(c, k) \in D_\partial$. -/
def boundaryPref (G : SimpleGraph D) (f : D → Rainbow V) : BoundaryVertex G f → Rainbow V :=
  fun u ↦ u.1.1

@[simp]
lemma boundaryPref_apply (G : SimpleGraph D) (f : D → Rainbow V) (u : BoundaryVertex G f) :
    boundaryPref G f u = u.1.1 := by rfl

/-- Boundary morphism $g_\partial : G \to G_\partial$, viewed as a
`WeakGraphHom` sending $d \mapsto (f(d), \dist(d, \partial C))$. -/
noncomputable def boundaryMorphism (G : SimpleGraph D) (f : D → Rainbow V) :
    WeakGraphHom G (boundaryGraph G f) where
  toFun d := ⟨boundaryMorphismFun G f d, d, rfl⟩
  map_adj_or_eq' d₁ d₂ hadj := by
    by_cases heq : boundaryMorphismFun G f d₁ = boundaryMorphismFun G f d₂
    · exact Or.inr (Subtype.ext heq)
    · exact Or.inl ⟨fun h ↦ heq (congrArg Subtype.val h), d₁, d₂, hadj, rfl, rfl⟩

@[simp]
lemma boundaryMorphism_apply_val (G : SimpleGraph D) (f : D → Rainbow V) (d : D) :
    (boundaryMorphism G f d).1 = (f d, boundaryDist G f d) := by rfl

/-- The boundary morphism is rainbow-preserving: `f d = boundaryPref G f (boundaryMorphism G f d)`.
-/
lemma isRainbowPreserving_boundaryMorphism (G : SimpleGraph D) (f : D → Rainbow V) :
    IsRainbowPreserving f (boundaryPref G f) (boundaryMorphism G f) :=
  (isRainbowPreserving_iff f (boundaryPref G f) (boundaryMorphism G f)).mpr fun _ ↦ rfl

/-- Under `HasReachableBoundary G f`, any edge of `boundaryGraph G f` between two distinct rainbows
connects vertices at distance $0$ from their boundaries. -/
lemma boundaryGraph_ne_rainbow_adj_zero {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {u v : BoundaryVertex G f}
    (hadj : (boundaryGraph G f).Adj u v) (hne : u.1.1 ≠ v.1.1) :
    u.1.2 = 0 ∧ v.1.2 = 0 := by
  obtain ⟨_, d₁, d₂, hadj_d, hd₁, hd₂⟩ := hadj
  have hf12 : f d₁ ≠ f d₂ := by
    have h1 : f d₁ = u.1.1 := congrArg Prod.fst hd₁
    have h2 : f d₂ = v.1.1 := congrArg Prod.fst hd₂
    exact h1 ▸ h2 ▸ hne
  obtain ⟨hb1, hb2⟩ := mem_regionBoundary_of_adj_ne hadj_d hf12
  have hz1 : boundaryDist G f d₁ = 0 := (boundaryDist_eq_zero_iff (hreach d₁)).mpr hb1
  have hz2 : boundaryDist G f d₂ = 0 := (boundaryDist_eq_zero_iff (hreach d₂)).mpr hb2
  exact ⟨(congrArg Prod.snd hd₁).symm.trans hz1, (congrArg Prod.snd hd₂).symm.trans hz2⟩

/-- Under `HasReachableBoundary G f`, the boundary of the $c$-region in `boundaryGraph G f`
consists precisely of the vertex `(c, 0)`. -/
lemma mem_regionBoundary_boundaryGraph_iff {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V) (u : BoundaryVertex G f) :
    u ∈ regionBoundary (boundaryGraph G f) (boundaryPref G f) c ↔ u.1 = (c, 0) := by
  rw [mem_regionBoundary_iff]
  constructor
  · rintro ⟨hc, v, hadj, hvc⟩
    rw [boundaryPref_apply] at hc hvc
    exact Prod.ext hc (boundaryGraph_ne_rainbow_adj_zero hreach hadj (hc.symm ▸ hvc.symm)).1
  · intro hu
    obtain ⟨d, hd⟩ := u.2
    have hfd : f d = c := (congrArg Prod.fst hd).trans (congrArg Prod.fst hu)
    have hzd : boundaryDist G f d = 0 := (congrArg Prod.snd hd).trans (congrArg Prod.snd hu)
    have hdbnd : d ∈ regionBoundary G f (f d) := (boundaryDist_eq_zero_iff (hreach d)).mp hzd
    obtain ⟨_, d', hadj', hne'⟩ := (mem_regionBoundary_iff G f (f d) d).mp hdbnd
    have heq_u : u = boundaryMorphism G f d := Subtype.ext hd.symm
    refine ⟨congrArg Prod.fst hu, boundaryMorphism G f d', ?_, ?_⟩
    · refine ⟨fun h ↦ hne' ?_, d, d', hadj', hd, rfl⟩
      exact (congrArg (fun x : BoundaryVertex G f ↦ x.1.1) (heq_u.symm.trans h)).symm
    · simpa [hfd] using hne'

/-- Under `HasReachableBoundary G f`, a dataset lies in `regionBoundary G f c` if and only if its
image under `boundaryMorphism G f` lies in the $c$-region boundary of `boundaryGraph G f`. -/
lemma boundaryMorphism_mem_regionBoundary_iff {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {c : Rainbow V} {d : D} :
    d ∈ regionBoundary G f c ↔
      boundaryMorphism G f d ∈ regionBoundary (boundaryGraph G f) (boundaryPref G f) c := by
  rw [mem_regionBoundary_boundaryGraph_iff hreach c, boundaryMorphism_apply_val]
  constructor
  · intro hd
    have hfd : f d = c := ((mem_regionBoundary_iff G f c d).mp hd).1
    exact Prod.ext hfd ((boundaryDist_eq_zero_iff (hreach d)).mpr (hfd ▸ hd))
  · intro hd
    have hfd : f d = c := congrArg Prod.fst hd
    have hzd : boundaryDist G f d = 0 := congrArg Prod.snd hd
    exact hfd ▸ (boundaryDist_eq_zero_iff (hreach d)).mp hzd

private lemma boundaryGraph_adj_of_succ {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {u v : BoundaryVertex G f}
    (hsame : u.1.1 = v.1.1) (hsucc : u.1.2 + 1 = v.1.2) :
    (boundaryGraph G f).Adj u v := by
  obtain ⟨d, hd⟩ := v.2
  obtain ⟨_, _, w, hwlen, hwreg, hwdist⟩ := exists_shortest_walk_to_boundary (hreach d)
  have hdv_len : w.length = u.1.2 + 1 := hwlen.trans ((congrArg Prod.snd hd).trans hsucc.symm)
  have h1le : 1 ≤ w.length := hdv_len ▸ Nat.succ_pos _
  have hadj01 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (i := 0) (by omega)
  have hd0_fun : boundaryMorphismFun G f (w.getVert 0) = v.1 := by
    simpa [SimpleGraph.Walk.getVert_zero] using hd
  have hd1_fun : boundaryMorphismFun G f (w.getVert 1) = u.1 := by
    apply Prod.ext
    · exact (hwreg 1 h1le).trans ((congrArg Prod.fst hd).trans hsame.symm)
    · have hdist1 := hwdist 1 h1le
      rw [hdv_len, Nat.add_sub_cancel] at hdist1
      exact hdist1
  refine ⟨fun huv ↦ ?_, w.getVert 1, w.getVert 0, hadj01.symm, hd1_fun, hd0_fun⟩
  have h2 := congrArg (fun x : BoundaryVertex G f ↦ x.1.2) huv
  omega

/-- Under `HasReachableBoundary G f`, two vertices in the same rainbow region of
`boundaryGraph G f` are adjacent if and only if their boundary distances differ by $1$. -/
lemma boundaryGraph_same_rainbow_adj_iff {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {u v : BoundaryVertex G f} (hsame : u.1.1 = v.1.1) :
    (boundaryGraph G f).Adj u v ↔ u.1.2 + 1 = v.1.2 ∨ v.1.2 + 1 = u.1.2 := by
  constructor
  · rintro ⟨hne, d₁, d₂, hadj, hd₁, hd₂⟩
    have hf12 : f d₁ = f d₂ :=
      (congrArg Prod.fst hd₁).trans (hsame.trans (congrArg Prod.fst hd₂).symm)
    have hdiff := boundaryDist_adj_diff_le_one (hreach d₁) hadj hf12
    have hs1 : boundaryDist G f d₁ = u.1.2 := congrArg Prod.snd hd₁
    have hs2 : boundaryDist G f d₂ = v.1.2 := congrArg Prod.snd hd₂
    have h12 : u.1.2 ≠ v.1.2 := fun h ↦ hne (Subtype.ext (Prod.ext hsame h))
    rw [hs1, hs2] at hdiff
    omega
  · rintro (h | h)
    · exact boundaryGraph_adj_of_succ hreach hsame h
    · exact (boundaryGraph_adj_of_succ hreach hsame.symm h).symm

private lemma boundaryGraph_adj_snd_le_add_one {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {x y : BoundaryVertex G f}
    (hadj : (boundaryGraph G f).Adj x y) : x.1.2 ≤ y.1.2 + 1 := by
  by_cases hsame : x.1.1 = y.1.1
  · rcases (boundaryGraph_same_rainbow_adj_iff hreach hsame).mp hadj with h | h <;> omega
  · have hz := (boundaryGraph_ne_rainbow_adj_zero hreach hadj hsame).1
    omega

private lemma boundaryGraph_walk_snd_le {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {x y : BoundaryVertex G f}
    (w : (boundaryGraph G f).Walk x y) : x.1.2 ≤ y.1.2 + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hstep := boundaryGraph_adj_snd_le_add_one hreach hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma walk_eq_cast_length {W : Type*} {G : SimpleGraph W} {a a' b : W}
    (h : a = a') (w : G.Walk a' b) : ∃ w' : G.Walk a b, w'.length = w.length := by
  subst h; exact ⟨w, rfl⟩

private lemma WeakGraphHom.exists_walk_map_length_le {D₁ D₂ : Type*}
    {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂} (g : WeakGraphHom G₁ G₂)
    {x y : D₁} (w : G₁.Walk x y) :
    ∃ w' : G₂.Walk (g x) (g y), w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases g.map_adj_or_eq hadj with hadj2 | heq
    · exact ⟨SimpleGraph.Walk.cons hadj2 w', by simp [SimpleGraph.Walk.length_cons]; omega⟩
    · obtain ⟨w'', hw''⟩ := walk_eq_cast_length heq w'
      exact ⟨w'', hw''.trans_le (hw'.trans (by simp [SimpleGraph.Walk.length_cons]))⟩

/-- Under `HasReachableBoundary G f`, the boundary rainbow graph
`(boundaryGraph G f, boundaryPref G f)` also has reachable boundaries. -/
lemma hasReachableBoundary_boundaryGraph {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) :
    HasReachableBoundary (boundaryGraph G f) (boundaryPref G f) := by
  intro u
  obtain ⟨d, hd⟩ := u.2
  obtain ⟨d', hr, hne⟩ := hreach d
  have heq : boundaryMorphism G f d = u := Subtype.ext hd
  refine ⟨boundaryMorphism G f d', ?_, ?_⟩
  · simpa [heq] using (boundaryMorphism G f).reachable_map hr
  · simpa [boundaryPref_apply, ← heq] using hne

/-- Under `HasReachableBoundary G f`, the graph distance from `u : BoundaryVertex G f` to its
rainbow region boundary in `boundaryGraph G f` equals `u.1.2`. -/
lemma boundaryDist_boundaryGraph {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (u : BoundaryVertex G f) :
    boundaryDist (boundaryGraph G f) (boundaryPref G f) u = u.1.2 := by
  obtain ⟨d, hd⟩ := u.2
  have heq_u : u = boundaryMorphism G f d := Subtype.ext hd.symm
  obtain ⟨d₀, hd₀, w, hwlen, _⟩ := exists_shortest_walk_to_boundary (hreach d)
  obtain ⟨w', hw'len⟩ := (boundaryMorphism G f).exists_walk_map_length_le w
  obtain ⟨w'', hw''len⟩ := walk_eq_cast_length heq_u w'
  have hu₀_mem : boundaryMorphism G f d₀ ∈
      regionBoundary (boundaryGraph G f) (boundaryPref G f) (boundaryPref G f u) := by
    rw [boundaryPref_apply, ← congrArg Prod.fst hd]
    exact (boundaryMorphism_mem_regionBoundary_iff hreach).mp hd₀
  have hupper : boundaryDist (boundaryGraph G f) (boundaryPref G f) u ≤ u.1.2 := by
    have hle : boundaryDist (boundaryGraph G f) (boundaryPref G f) u ≤ w''.length :=
      Nat.sInf_le ⟨boundaryMorphism G f d₀, hu₀_mem, w'', rfl⟩
    exact hle.trans (hw''len.trans_le (hw'len.trans (hwlen.trans (congrArg Prod.snd hd)).le))
  obtain ⟨u₀, hu₀, w_min, hw_min_len, _⟩ :=
    exists_shortest_walk_to_boundary (hasReachableBoundary_boundaryGraph hreach u)
  have hu₀_zero : u₀.1.2 = 0 :=
    congrArg Prod.snd ((mem_regionBoundary_boundaryGraph_iff hreach (boundaryPref G f u) u₀).mp hu₀)
  have hlower : u.1.2 ≤ boundaryDist (boundaryGraph G f) (boundaryPref G f) u := by
    have hle := boundaryGraph_walk_snd_le hreach w_min
    omega
  exact le_antisymm hupper hlower

end BoundaryRainbowGraph

section TheoremThreeAndLineReduction

variable {D V : Type*} [Fintype V]

private lemma isProbDist_indicator_singleton_bg (v₀ : V) :
    IsProbDist (({v₀} : Set V).indicator (1 : V → ℝ)) := by
  classical
  rw [isProbDist_iff]
  exact ⟨fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v, by simp [Set.indicator_apply]⟩

private lemma isOptimalMechanism_congr_bg {D₀ : Type*} {G : SimpleGraph D₀} {f : D₀ → Rainbow V}
    {ε : ℝ} {S₁ S₂ : (D₀ → V → ℝ) → Prop} (hiff : ∀ M, S₁ M ↔ S₂ M) {M : D₀ → V → ℝ}
    (hopt : IsOptimalMechanism G f ε S₁ M) : IsOptimalMechanism G f ε S₂ M := by
  rw [isOptimalMechanism_iff] at hopt ⊢
  exact ⟨hopt.1, hopt.2.1, (hiff M).mp hopt.2.2.1,
    fun M' hk hdp hS hdom ↦ hopt.2.2.2 M' hk hdp ((hiff M').mpr hS) hdom⟩

private lemma isGreatestMechanism_congr_bg {D₀ : Type*} {G : SimpleGraph D₀} {f : D₀ → Rainbow V}
    {ε : ℝ} {S₁ S₂ : (D₀ → V → ℝ) → Prop} (hiff : ∀ M, S₁ M ↔ S₂ M) {M : D₀ → V → ℝ}
    (hmax : IsGreatestMechanism G f ε S₁ M) : IsGreatestMechanism G f ε S₂ M := by
  rw [isGreatestMechanism_iff] at hmax ⊢
  exact ⟨hmax.1, hmax.2.1, (hiff M).mp hmax.2.2.1,
    fun M' hk hdp hS ↦ hmax.2.2.2 M' hk hdp ((hiff M').mpr hS)⟩

private lemma nonempty_regionBoundary_boundaryGraph_iff {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V) :
    (regionBoundary (boundaryGraph G f) (boundaryPref G f) c).Nonempty ↔
      (regionBoundary G f c).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    have hu_eq : u.1 = (c, 0) := (mem_regionBoundary_boundaryGraph_iff hreach c u).mp hu
    obtain ⟨d, hd⟩ := u.2
    have hfd : f d = c := (congrArg Prod.fst hd).trans (congrArg Prod.fst hu_eq)
    have hzd : boundaryDist G f d = 0 := (congrArg Prod.snd hd).trans (congrArg Prod.snd hu_eq)
    exact ⟨d, hfd ▸ (boundaryDist_eq_zero_iff (hreach d)).mp hzd⟩
  · rintro ⟨d, hd⟩
    exact ⟨boundaryMorphism G f d, (boundaryMorphism_mem_regionBoundary_iff hreach).mp hd⟩

/-- Theorem 3, greatest-mechanism form: under
`HasReachableBoundary G f` and $\varepsilon \ge 0$, pulling back an optimal $\varepsilon$-DP
mechanism on `boundaryGraph G f` with boundary `m` yields a greatest $\varepsilon$-DP mechanism on
`(G, f)` with boundary `m`. -/
theorem pullback_isGreatestMechanism_of_boundaryGraph {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {ε : ℝ} (hε : 0 ≤ ε) {m : Rainbow V → V → ℝ}
    {M_bnd : BoundaryVertex G f → V → ℝ}
    (hopt : IsOptimalMechanism (boundaryGraph G f) (boundaryPref G f) ε
      (fun M ↦ HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m) M_bnd) :
    IsGreatestMechanism G f ε (fun M ↦ HasBoundaryDist G f M m)
      (fun d ↦ M_bnd (boundaryMorphism G f d)) := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    have hopt' := (isOptimalMechanism_iff _ _ _ _ M_bnd).mp hopt
    obtain ⟨v₀⟩ := (hopt'.1 (boundaryMorphism G f d₀)).nonempty
    let m' : Rainbow V → V → ℝ := fun c ↦
      if (regionBoundary (boundaryGraph G f) (boundaryPref G f) c).Nonempty then m c
      else ({v₀} : Set V).indicator 1
    have hm' : ∀ c, IsProbDist (m' c) := fun c ↦ by
      dsimp only [m']; split_ifs with hne
      · obtain ⟨u, hu⟩ := hne
        rw [← (hasBoundaryDist_iff _ _ _ _).mp hopt'.2.2.1 c u hu]
        exact hopt'.1 u
      · exact isProbDist_indicator_singleton_bg v₀
    have hiff_bnd : ∀ M : BoundaryVertex G f → V → ℝ,
        HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m ↔
          HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m' := by
      intro M
      simp only [hasBoundaryDist_iff]
      refine forall₂_congr fun c u ↦ forall_congr' fun hu ↦ ?_
      have hne : (regionBoundary (boundaryGraph G f) (boundaryPref G f) c).Nonempty := ⟨u, hu⟩
      simp [m', hne]
    have hiff_G : ∀ M : D → V → ℝ, HasBoundaryDist G f M m ↔ HasBoundaryDist G f M m' := by
      intro M
      simp only [hasBoundaryDist_iff]
      refine forall₂_congr fun c d ↦ forall_congr' fun hd ↦ ?_
      have hne : (regionBoundary (boundaryGraph G f) (boundaryPref G f) c).Nonempty :=
        (nonempty_regionBoundary_boundaryGraph_iff hreach c).mpr ⟨d, hd⟩
      simp [m', hne]
    have hmax_bnd := isGreatestMechanism_optimalMechanism (boundaryGraph G f) (boundaryPref G f)
      hε m' hm' ⟨M_bnd, hopt'.1, hopt'.2.1, (hiff_bnd M_bnd).mp hopt'.2.2.1⟩
    have hM_bnd_eq : M_bnd = optimalMechanism (boundaryGraph G f) (boundaryPref G f) ε m' :=
      (isOptimalMechanism_congr_bg hiff_bnd hopt).eq_of_isGreatestMechanism hmax_bnd
    let M_pb : D → V → ℝ := fun d ↦ M_bnd (boundaryMorphism G f d)
    have hpb_k : IsDiscreteMarkovKernel M_pb :=
      (boundaryMorphism G f).pullback_isDiscreteMarkovKernel hopt'.1
    have hpb_dp : IsPureDP G.Adj M_pb ε :=
      (boundaryMorphism G f).pullback_isPureDP (fun u v ↦ (hopt'.1 u).nonneg v) hε hopt'.2.1
    have hpb_bnd : HasBoundaryDist G f M_pb m := pullback_hasBoundaryDist_of_mapsTo
      (boundaryMorphism G f) (fun c d hd ↦ (boundaryMorphism_mem_regionBoundary_iff hreach).mp hd)
      hopt'.2.2.1
    have hmax_G := isGreatestMechanism_optimalMechanism G f hε m' hm'
      ⟨M_pb, hpb_k, hpb_dp, (hiff_G M_pb).mp hpb_bnd⟩
    have hpb_eq : M_pb = optimalMechanism G f ε m' := by
      ext d v
      dsimp only [M_pb]
      rw [hM_bnd_eq, optimalMechanism_of_reachable ε m'
          (hasReachableBoundary_boundaryGraph hreach (boundaryMorphism G f d)),
        optimalMechanism_of_reachable ε m' (hreach d),
        boundaryPref_apply, boundaryDist_boundaryGraph hreach, boundaryMorphism_apply_val]
    rw [← hpb_eq] at hmax_G
    exact isGreatestMechanism_congr_bg (fun M ↦ (hiff_G M).symm) hmax_G
  · rw [not_nonempty_iff] at hD
    simp only [isGreatestMechanism_iff, isPureDP_iff_singleton, hasBoundaryDist_iff, dominates_iff]
    exact ⟨fun d ↦ False.elim (hD.false d), fun d ↦ False.elim (hD.false d),
      fun _ d ↦ False.elim (hD.false d), fun _ _ _ _ d ↦ False.elim (hD.false d)⟩

/-- Theorem 3: pulling back an optimal $\varepsilon$-DP
mechanism `M_bnd` on `boundaryGraph G f` yields the unique optimal boundary homogeneous
$\varepsilon$-DP mechanism on `(G, f)` with the same boundary probabilities `m`. -/
theorem pullback_optimal_of_boundaryGraph {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) {ε : ℝ} (hε : 0 ≤ ε) {m : Rainbow V → V → ℝ}
    {M_bnd : BoundaryVertex G f → V → ℝ}
    (hopt : IsOptimalMechanism (boundaryGraph G f) (boundaryPref G f) ε
      (fun M ↦ HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m) M_bnd) :
    IsOptimalMechanism G f ε (fun M ↦ HasBoundaryDist G f M m)
      (fun d ↦ M_bnd (boundaryMorphism G f d)) :=
  (pullback_isGreatestMechanism_of_boundaryGraph hreach hε hopt).isOptimalMechanism

/-- Theorem 3 stated explicitly with `IsBoundaryHomogeneous`:
the pullback of `M_bnd` is boundary homogeneous, optimal in the class of boundary homogeneous
$\varepsilon$-DP mechanisms with boundary `m`, and the unique such optimal mechanism. -/
theorem pullback_optimal_isBoundaryHomogeneous_of_boundaryGraph {G : SimpleGraph D}
    {f : D → Rainbow V} (hreach : HasReachableBoundary G f) {ε : ℝ} (hε : 0 ≤ ε)
    {m : Rainbow V → V → ℝ} {M_bnd : BoundaryVertex G f → V → ℝ}
    (hopt : IsOptimalMechanism (boundaryGraph G f) (boundaryPref G f) ε
      (fun M ↦ HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m) M_bnd) :
    IsOptimalMechanism G f ε
        (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m)
        (fun d ↦ M_bnd (boundaryMorphism G f d)) ∧
      ∀ M' : D → V → ℝ,
        IsOptimalMechanism G f ε
          (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m) M' →
        M' = fun d ↦ M_bnd (boundaryMorphism G f d) := by
  have hmax := pullback_isGreatestMechanism_of_boundaryGraph hreach hε hopt
  have hopt_G := hmax.isOptimalMechanism
  have hopt_bh : IsOptimalMechanism G f ε
      (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m)
      (fun d ↦ M_bnd (boundaryMorphism G f d)) :=
    isOptimalMechanism_congr_bg (fun _ ↦ ⟨fun h ↦ ⟨h.isBoundaryHomogeneous, h⟩, fun h ↦ h.2⟩)
      hopt_G
  refine ⟨hopt_bh, fun M' hM' ↦ ?_⟩
  exact unique_optimal_isBoundaryHomogeneous G f hε m hM' hopt_bh

/-- Under `HasReachableBoundary G f`, on any finite $c$-region of `boundaryGraph G f`, a vertex
`(c, k)` belongs to `Set.range (boundaryMorphismFun G f)` if and only if `k` is strictly less than
the cardinality of that region. -/
lemma boundaryDist_mem_range_iff_lt_card {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite) (k : ℕ) :
    (c, k) ∈ Set.range (boundaryMorphismFun G f) ↔ k < hfin.toFinset.card := by
  let T : Finset ℕ := hfin.toFinset.image (fun u : BoundaryVertex G f ↦ u.1.2)
  have hT_card : T.card = hfin.toFinset.card := by
    refine Finset.card_image_of_injOn fun u hu v hv huv ↦ Subtype.ext (Prod.ext ?_ huv)
    have hu' : u.1.1 = c := (mem_region_iff (boundaryPref G f) c u).mp (hfin.mem_toFinset.mp hu)
    have hv' : v.1.1 = c := (mem_region_iff (boundaryPref G f) c v).mp (hfin.mem_toFinset.mp hv)
    exact hu'.trans hv'.symm
  have hT_mem : ∀ j : ℕ, j ∈ T ↔ (c, j) ∈ Set.range (boundaryMorphismFun G f) := fun j ↦ by
    simp only [T, Finset.mem_image, Set.Finite.mem_toFinset, mem_region_iff, boundaryPref_apply]
    exact ⟨fun ⟨u, huc, huj⟩ ↦ huj ▸ huc ▸ u.2, fun hj ↦ ⟨⟨(c, j), hj⟩, rfl, rfl⟩⟩
  have hT_down : ∀ {a b : ℕ}, a ≤ b → b ∈ T → a ∈ T := fun {a b} hab hb ↦ by
    rw [hT_mem] at hb ⊢
    obtain ⟨d, hd⟩ := hb
    obtain ⟨_, _, w, hwlen, hwreg, hwdist⟩ := exists_shortest_walk_to_boundary (hreach d)
    have hwlen_eq : w.length = b := hwlen.trans (congrArg Prod.snd hd)
    have hjle : b - a ≤ w.length := hwlen_eq ▸ Nat.sub_le b a
    refine ⟨w.getVert (b - a), Prod.ext ((hwreg (b - a) hjle).trans (congrArg Prod.fst hd)) ?_⟩
    have hda := hwdist (b - a) hjle
    rw [hwlen_eq] at hda
    rw [boundaryMorphismFun_apply]; dsimp only; rw [hda]; omega
  rw [← hT_mem, ← hT_card]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ T := fun j hj ↦
      hT_down (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk
    exact (Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card hsub)
  · intro hk
    by_contra hnot
    have hsub : T ⊆ Finset.range k := fun j hj ↦ by
      rw [Finset.mem_range]
      by_contra hle
      exact hnot (hT_down (Nat.le_of_not_gt hle) hj)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega

/-- Graph isomorphism between the induced $c$-region of `boundaryGraph G f` (when finite and
under `HasReachableBoundary G f`) and the path graph `SimpleGraph.pathGraph n` where
`n = hfin.toFinset.card`. -/
noncomputable def boundaryRegionIsoPathGraph {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite) {n : ℕ} (hn : hfin.toFinset.card = n) :
    (boundaryGraph G f).induce (region (boundaryPref G f) c) ≃g SimpleGraph.pathGraph n where
  toFun u := ⟨u.1.1.2, hn ▸ (boundaryDist_mem_range_iff_lt_card hreach c hfin u.1.1.2).mp (by
    have huc : u.1.1.1 = c := (mem_region_iff (boundaryPref G f) c u.1).mp u.2
    have heq : u.1.1 = (c, u.1.1.2) := Prod.ext huc rfl
    exact heq ▸ u.1.2)⟩
  invFun i := ⟨⟨(c, i.1), (boundaryDist_mem_range_iff_lt_card hreach c hfin i.1).mpr (hn ▸ i.2)⟩,
    (mem_region_iff (boundaryPref G f) c _).mpr rfl⟩
  left_inv u := by
    have huc : u.1.1.1 = c := (mem_region_iff (boundaryPref G f) c u.1).mp u.2
    exact Subtype.ext (Subtype.ext (Prod.ext huc.symm rfl))
  right_inv _ := Fin.ext rfl
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    have huc : u.1.1.1 = c := (mem_region_iff (boundaryPref G f) c u.1).mp u.2
    have hvc : v.1.1.1 = c := (mem_region_iff (boundaryPref G f) c v.1).mp v.2
    exact (boundaryGraph_same_rainbow_adj_iff hreach (huc.trans hvc.symm)).symm

@[simp]
lemma boundaryRegionIsoPathGraph_apply_val {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite) {n : ℕ} (hn : hfin.toFinset.card = n)
    (u : region (boundaryPref G f) c) :
    (boundaryRegionIsoPathGraph hreach c hfin hn u).1 = u.1.1.2 := by rfl

@[simp]
lemma boundaryRegionIsoPathGraph_symm_apply_val {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite) {n : ℕ} (hn : hfin.toFinset.card = n)
    (i : Fin n) :
    ((boundaryRegionIsoPathGraph hreach c hfin hn).symm i).1.1 = (c, i.1) := by rfl

/-- Finite-line agreement theorem: on any finite nonempty $c$-region of `boundaryGraph G f`
isomorphic to `SimpleGraph.pathGraph n`, the optimal mechanism `M_bnd` on `boundaryGraph G f`
agrees vertex-by-vertex with the optimal `(n, c)`-line mechanism `M_line` on `pathGraph n`. -/
theorem boundaryGraph_optimal_eq_lineMechanism_of_iso {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite) {n : ℕ} [NeZero n]
    (hn : hfin.toFinset.card = n) {ε : ℝ} (hε : 0 ≤ ε) {m : Rainbow V → V → ℝ}
    {M_bnd : BoundaryVertex G f → V → ℝ} {M_line : Fin n → V → ℝ}
    (hopt_bnd : IsOptimalMechanism (boundaryGraph G f) (boundaryPref G f) ε
      (fun M ↦ HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m) M_bnd)
    (hopt_line : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
      (fun M ↦ HasLineBoundary n M (m c)) M_line)
    (u : region (boundaryPref G f) c) :
    M_bnd u.1 = M_line (boundaryRegionIsoPathGraph hreach c hfin hn u) := by
  classical
  have hn_pos : 0 < hfin.toFinset.card := hn ▸ Nat.pos_of_ne_zero (NeZero.ne n)
  let u₀ : BoundaryVertex G f :=
    ⟨(c, 0), (boundaryDist_mem_range_iff_lt_card hreach c hfin 0).mpr hn_pos⟩
  have hu₀_bnd : u₀ ∈ regionBoundary (boundaryGraph G f) (boundaryPref G f) c :=
    (mem_regionBoundary_boundaryGraph_iff hreach c u₀).mpr rfl
  have hopt_bnd' := (isOptimalMechanism_iff _ _ _ _ M_bnd).mp hopt_bnd
  have hmc : IsProbDist (m c) := by
    rw [← (hasBoundaryDist_iff _ _ _ _).mp hopt_bnd'.2.2.1 c u₀ hu₀_bnd]
    exact hopt_bnd'.1 u₀
  have hmax_line := isGreatestMechanism_lineMechanism n c hε hmc
  have hline_eq : M_line = fun i ↦ lineMechanism c (m c) ε i.1 :=
    hopt_line.eq_of_isGreatestMechanism hmax_line
  obtain ⟨v₀⟩ := hmc.nonempty
  let m' : Rainbow V → V → ℝ := fun c' ↦
    if (regionBoundary (boundaryGraph G f) (boundaryPref G f) c').Nonempty then m c'
    else ({v₀} : Set V).indicator 1
  have hm' : ∀ c', IsProbDist (m' c') := fun c' ↦ by
    dsimp only [m']; split_ifs with hne
    · obtain ⟨w, hw⟩ := hne
      rw [← (hasBoundaryDist_iff _ _ _ _).mp hopt_bnd'.2.2.1 c' w hw]
      exact hopt_bnd'.1 w
    · exact isProbDist_indicator_singleton_bg v₀
  have hiff_bnd : ∀ M : BoundaryVertex G f → V → ℝ,
      HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m ↔
        HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m' := by
    intro M
    simp only [hasBoundaryDist_iff]
    refine forall₂_congr fun c' w ↦ forall_congr' fun hw ↦ ?_
    have hne : (regionBoundary (boundaryGraph G f) (boundaryPref G f) c').Nonempty := ⟨w, hw⟩
    simp [m', hne]
  have hmax_bnd := isGreatestMechanism_optimalMechanism (boundaryGraph G f) (boundaryPref G f)
    hε m' hm' ⟨M_bnd, hopt_bnd'.1, hopt_bnd'.2.1, (hiff_bnd M_bnd).mp hopt_bnd'.2.2.1⟩
  have hbnd_eq : M_bnd = optimalMechanism (boundaryGraph G f) (boundaryPref G f) ε m' :=
    (isOptimalMechanism_congr_bg hiff_bnd hopt_bnd).eq_of_isGreatestMechanism hmax_bnd
  have hm'c : m' c = m c := by
    have hne : (regionBoundary (boundaryGraph G f) (boundaryPref G f) c).Nonempty := ⟨u₀, hu₀_bnd⟩
    simp [m', hne]
  have huc : boundaryPref G f u.1 = c := (mem_region_iff (boundaryPref G f) c u.1).mp u.2
  rw [hbnd_eq, optimalMechanism_of_reachable ε m' (hasReachableBoundary_boundaryGraph hreach u.1),
    huc, hm'c, boundaryDist_boundaryGraph hreach u.1, hline_eq]
  rfl

/-- Existential finite-line reduction theorem: for any finite nonempty $c$-region of
`boundaryGraph G f`, there exist $n > 0$, a graph isomorphism onto `SimpleGraph.pathGraph n`, and
the greatest $(n, c)$-line $\varepsilon$-DP mechanism `M_line` matching `M_bnd` on the $c$-region
and matching the pullback `(M_bnd ∘ boundaryMorphism G f)` on every dataset $d$ with $f(d) = c$.
-/
theorem exists_pathGraph_iso_and_optimal_eq_of_finite {G : SimpleGraph D} {f : D → Rainbow V}
    (hreach : HasReachableBoundary G f) (c : Rainbow V)
    (hfin : (region (boundaryPref G f) c).Finite)
    (hne : (region (boundaryPref G f) c).Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    {m : Rainbow V → V → ℝ} {M_bnd : BoundaryVertex G f → V → ℝ}
    (hopt_bnd : IsOptimalMechanism (boundaryGraph G f) (boundaryPref G f) ε
      (fun M ↦ HasBoundaryDist (boundaryGraph G f) (boundaryPref G f) M m) M_bnd) :
    ∃ (n : ℕ) (_ : NeZero n)
      (e : (boundaryGraph G f).induce (region (boundaryPref G f) c) ≃g SimpleGraph.pathGraph n)
      (M_line : Fin n → V → ℝ),
      IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
        (fun M ↦ HasLineBoundary n M (m c)) M_line ∧
      (∀ u : region (boundaryPref G f) c, M_bnd u.1 = M_line (e u)) ∧
      (∀ d : D, f d = c → ∃ i : Fin n, i.1 = boundaryDist G f d ∧
        M_bnd (boundaryMorphism G f d) = M_line i) := by
  let n := hfin.toFinset.card
  have hpos : 0 < n := Finset.card_pos.mpr <| by
    obtain ⟨u, hu⟩ := hne; exact ⟨u, hfin.mem_toFinset.mpr hu⟩
  have hnz : NeZero n := ⟨Nat.ne_of_gt hpos⟩
  let e := boundaryRegionIsoPathGraph hreach c hfin (n := n) rfl
  let u₀ : BoundaryVertex G f :=
    ⟨(c, 0), (boundaryDist_mem_range_iff_lt_card hreach c hfin 0).mpr hpos⟩
  have hu₀_bnd : u₀ ∈ regionBoundary (boundaryGraph G f) (boundaryPref G f) c :=
    (mem_regionBoundary_boundaryGraph_iff hreach c u₀).mpr rfl
  have hopt_bnd' := (isOptimalMechanism_iff _ _ _ _ M_bnd).mp hopt_bnd
  have hmc : IsProbDist (m c) := by
    rw [← (hasBoundaryDist_iff _ _ _ _).mp hopt_bnd'.2.2.1 c u₀ hu₀_bnd]
    exact hopt_bnd'.1 u₀
  have hmax_line := isGreatestMechanism_lineMechanism n c hε hmc
  refine ⟨n, hnz, e, fun i ↦ lineMechanism c (m c) ε i.1, hmax_line, ?_, ?_⟩
  · intro u
    exact boundaryGraph_optimal_eq_lineMechanism_of_iso hreach c hfin rfl hε
      hopt_bnd hmax_line.isOptimalMechanism u
  · intro d hd
    let u : region (boundaryPref G f) c :=
      ⟨boundaryMorphism G f d, (mem_region_iff (boundaryPref G f) c _).mpr hd⟩
    refine ⟨e u, rfl, ?_⟩
    exact boundaryGraph_optimal_eq_lineMechanism_of_iso hreach c hfin rfl hε
      hopt_bnd hmax_line.isOptimalMechanism u

end TheoremThreeAndLineReduction

end Papers.arxiv_2202_03974
