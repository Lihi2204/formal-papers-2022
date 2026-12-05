module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.EdgeInsert
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarContract
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Plane Graph, Level, and Good-Vertex Definitions for 5-Coloring Reconfiguration

Formalizes the Section 2 definitions and structural lemmas of Cranston and Mahmoud,
*5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles* (`arXiv:2208.02228`,
`main7.tex` lines 170–233, 255–257, and 529–541):

- **Short-odd-cycle predicates**: `NoThreeCycle`, `NoFiveCycle`, `NoShortOddCycles`, and their
  vertex-level characterizations (`noThreeCycle_iff_not_exists_adj`,
  `noFiveCycle_iff_not_exists_vertices`).
- **Minimum degree**: `minDeg`, `le_minDeg_iff`, and `minDeg_le_ncard_neighborSet`.
- **Faces and boundary incidences**: `Face`, `faceLength`, `faceVertexSet`, `faceIncidenceCount`,
  and facial handshaking identities (`sum_faceIncidenceCount_eq_faceLength`,
  `sum_faceIncidenceCount_over_faces_eq_ncard_neighborSet`).
- **Separating cycles, Type 1/2 plane graphs, vertex levels, and good vertices**:
  `IsSeparatingCycle`, `IsJordanSeparatingSevenCycle`, `IsTypeOnePlaneGraph`,
  `IsTypeTwoPlaneGraph`, `levelOneSet`–`levelFourSet`, `levelLeTwoSet`,
  `HasThreeDistinctFaces`, `oppositeFace`, `oppositeFace_spec`, `IsGoodNeighbor`, `IsGoodVertex`.
- **Structural lemmas on short-odd-cycle plane graphs**: `four_le_faceLength_of_two_le_minDeg`,
  `faceLength_ne_five_of_noShortOddCycles`, `faceWalk_nodup_of_faceLength_eq_four`,
  `faceWalk_nodup_of_faceLength_eq_seven`, `sevenCycle_no_chord_of_noShortOddCycles`,
  `exists_fourFace_nonneighbor_of_isGoodNeighbor`, `exists_isPlanarMap_contractEdge_fourFace`,
  and `noThreeCycle_contractEdge_fourFace`.

## Source correspondence

Corresponds to `main7.tex` lines 172–200 (definitions), Footnote 1
(lines 255–257), and the proof of  (lines 529–541).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section ShortOddCycles

variable {V : Type*}

/-- A simple graph `G` has *no `3`-cycles* if it is `K₃`-free (`G.CliqueFree 3`). -/
def NoThreeCycle (G : SimpleGraph V) : Prop := G.CliqueFree 3

/-- Definitional unfolding of `NoThreeCycle`. -/
@[simp] lemma noThreeCycle_iff (G : SimpleGraph V) : NoThreeCycle G ↔ G.CliqueFree 3 := Iff.rfl

/-- `NoThreeCycle G` holds if and only if no three vertices of `G` are pairwise adjacent. -/
lemma noThreeCycle_iff_not_exists_adj (G : SimpleGraph V) :
    NoThreeCycle G ↔ ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  classical
  constructor
  · rintro h3 ⟨a, b, c, hab, hbc, hac⟩
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc.ne]
      · simp [hab.ne, hac.ne]
    refine h3 {a, b, c} ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm
            | exact hac | exact hac.symm
  · rintro hnot s ⟨hcl, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    exact hnot ⟨a, b, c, hcl (by simp) (by simp) hab, hcl (by simp) (by simp) hbc,
      hcl (by simp) (by simp) hac⟩

/-- In a `3`-cycle-free graph, two neighbors of a common vertex cannot be adjacent. -/
lemma NoThreeCycle.not_adj_of_adj {G : SimpleGraph V} (h : NoThreeCycle G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c :=
  fun hac ↦ (noThreeCycle_iff_not_exists_adj G).mp h ⟨a, b, c, hab, hbc, hac⟩

/-- A simple graph `G` has *no `5`-cycles* if it contains no closed cycle walk of length `5`. -/
def NoFiveCycle (G : SimpleGraph V) : Prop :=
  ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 5

/-- Definitional unfolding of `NoFiveCycle`. -/
@[simp] lemma noFiveCycle_iff (G : SimpleGraph V) :
    NoFiveCycle G ↔ ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 5 := Iff.rfl

/-- `NoFiveCycle G` holds if and only if no five distinct vertices `v₀, v₁, v₂, v₃, v₄` form a
`5`-cycle in `G`. -/
lemma noFiveCycle_iff_not_exists_vertices (G : SimpleGraph V) :
    NoFiveCycle G ↔
      ¬ ∃ v₀ v₁ v₂ v₃ v₄ : V,
        [v₀, v₁, v₂, v₃, v₄].Nodup ∧
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀ := by
  constructor
  · rintro h5 ⟨v₀, v₁, v₂, v₃, v₄, hnd, h01, h12, h23, h34, h40⟩
    let q : G.Walk v₁ v₀ := .cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))
    have hperm : List.Perm [v₁, v₂, v₃, v₄, v₀] [v₀, v₁, v₂, v₃, v₄] := by
      simpa using (List.perm_append_comm (l₁ := [v₀]) (l₂ := [v₁, v₂, v₃, v₄])).symm
    have hq_path : q.IsPath := (Walk.isPath_def q).mpr (hperm.nodup_iff.mpr hnd)
    have hnot_edge : s(v₀, v₁) ∉ q.edges := by
      simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true, not_or] at hnd
      rcases hnd with ⟨⟨h01', h02', h03', h04'⟩, ⟨_, _, h14'⟩, _, _⟩
      rintro ((h | h) | (h | h) | (h | h) | (h | h))
      all_goals first | exact h01' h.1 | exact h02' h.1 | exact h03' h.1 | exact h04' h.1
                      | exact h14' h.2
    exact h5 ⟨v₀, .cons h01 q, (Walk.cons_isCycle_iff q h01).mpr ⟨hq_path, hnot_edge⟩, rfl⟩
  · rintro hnot ⟨u, p, hp, hlen⟩
    match p with
    | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23
        (.cons (v := v₄) h34 (.cons h40 .nil)))) =>
      have hnd_tail : [v₁, v₂, v₃, v₄, u].Nodup := hp.support_nodup
      have hperm : List.Perm [u, v₁, v₂, v₃, v₄] [v₁, v₂, v₃, v₄, u] := by
        simpa using List.perm_append_comm (l₁ := [u]) (l₂ := [v₁, v₂, v₃, v₄])
      exact hnot ⟨u, v₁, v₂, v₃, v₄, hperm.nodup_iff.mpr hnd_tail, h01, h12, h23, h34, h40⟩
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => simp at hlen

/-- A simple graph `G` has *no short odd cycles* if it has neither `3`-cycles nor `5`-cycles. -/
def NoShortOddCycles (G : SimpleGraph V) : Prop := NoThreeCycle G ∧ NoFiveCycle G

/-- Definitional unfolding of `NoShortOddCycles`. -/
@[simp] lemma noShortOddCycles_iff (G : SimpleGraph V) :
    NoShortOddCycles G ↔ NoThreeCycle G ∧ NoFiveCycle G := Iff.rfl

end ShortOddCycles

section MinimumDegree

variable {V : Type*}

/-- Minimum vertex degree $\delta(G)$ of a finite simple graph `G` (or `0` if `V` is empty). -/
noncomputable def minDeg [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact if h : (Finset.univ : Finset V).Nonempty then
    (Finset.univ.image fun v : V ↦ (G.neighborSet v).ncard).min' (h.image _)
  else 0

/-- Lower-bound characterization of `minDeg` on a nonempty finite graph. -/
lemma le_minDeg_iff [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ minDeg G ↔ ∀ v : V, k ≤ (G.neighborSet v).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold minDeg; dsimp only
  split_ifs with h
  · simp [Finset.le_min'_iff]
  · exact (h Finset.univ_nonempty).elim

/-- Every vertex degree in a finite graph is at least `minDeg G`. -/
lemma minDeg_le_ncard_neighborSet [Finite V] (G : SimpleGraph V) (v : V) :
    minDeg G ≤ (G.neighborSet v).ncard := by
  have _ : Nonempty V := ⟨v⟩
  exact (le_minDeg_iff G (minDeg G)).mp le_rfl v

/-- Some vertex of a nonempty finite graph attains the minimum degree `minDeg G`. -/
lemma exists_ncard_neighborSet_eq_minDeg [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, (G.neighborSet v).ncard = minDeg G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold minDeg; dsimp only
  split_ifs with h
  · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image fun v : V ↦ (G.neighborSet v).ncard) (h.image _))
    exact ⟨v, hv⟩
  · exact (h Finset.univ_nonempty).elim

/-- A nonempty finite graph has `minDeg G ≤ k` iff some vertex has degree at most `k`. -/
lemma minDeg_le_iff_exists [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    minDeg G ≤ k ↔ ∃ v : V, (G.neighborSet v).ncard ≤ k := by
  constructor
  · intro hmin
    obtain ⟨v, hv⟩ := exists_ncard_neighborSet_eq_minDeg G
    exact ⟨v, hv ▸ hmin⟩
  · rintro ⟨v, hv⟩
    exact (minDeg_le_ncard_neighborSet G v).trans hv

end MinimumDegree

section Faces

variable {V : Type*}

/-- The type $F(G)$ of faces of a rotation system `R`, defined as `R.facePerm`-orbits
on `G.Dart`. -/
abbrev Face {G : SimpleGraph V} (R : G.RotationScheme) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

/-- The length $d(f)$ of a face `f : Face R`. -/
noncomputable def faceLength {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) : ℕ :=
  Quotient.lift R.faceLen (fun _ _ h ↦ R.faceLen_of_sameCycle h) f

/-- Face length of the face class `⟦d⟧` equals `R.faceLen d`. -/
@[simp] lemma faceLength_mk {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    faceLength R (⟦d⟧ : Face R) = R.faceLen d := by rfl

/-- The set $V(f)$ of vertices incident to a face `f : Face R`. -/
def faceVertexSet {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) : Set V :=
  {v | ∃ d : G.Dart, (⟦d⟧ : Face R) = f ∧ d.fst = v}

/-- Membership characterization for `faceVertexSet`. -/
@[simp] lemma mem_faceVertexSet_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) :
    v ∈ faceVertexSet R f ↔ ∃ d : G.Dart, (⟦d⟧ : Face R) = f ∧ d.fst = v := Iff.rfl

/-- Every face in a finite rotation system has strictly positive length. -/
lemma faceLength_pos [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) :
    0 < faceLength R f :=
  Quotient.inductionOn f fun d ↦ R.faceLen_pos (R.hasFiniteFace_of_finite d)

/-- The multiplicity with which vertex `v` appears along the boundary walk of face `f`
(Footnote 1 of `main7.tex`). -/
noncomputable def faceIncidenceCount {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) : ℕ :=
  {d : G.Dart | (⟦d⟧ : Face R) = f ∧ d.fst = v}.ncard

/-- Definitional expansion of `faceIncidenceCount`. -/
lemma faceIncidenceCount_def {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) :
    faceIncidenceCount R f v = {d : G.Dart | (⟦d⟧ : Face R) = f ∧ d.fst = v}.ncard := by rfl

/-- `v` lies on `faceVertexSet R f` iff `faceIncidenceCount R f v` is positive. -/
lemma faceIncidenceCount_pos_iff_mem_faceVertexSet [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (f : Face R) (v : V) :
    0 < faceIncidenceCount R f v ↔ v ∈ faceVertexSet R f := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  simp only [faceIncidenceCount, Set.ncard_pos (Set.toFinite _), Set.Nonempty,
    Set.mem_ofPred_eq, mem_faceVertexSet_iff]

private lemma ncard_fiber_sum {α β : Type*} [Finite α] [Fintype β]
    (S : Set α) (g : α → β) :
    ∑ b ∈ Finset.univ, {a : α | a ∈ S ∧ g a = b}.ncard = S.ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hpart : (Finset.univ : Finset β).biUnion
      (fun b ↦ ({a : α | a ∈ S ∧ g a = b}.toFinset)) = S.toFinset := by
    ext a; simp
  have hdisj : ((Finset.univ : Finset β) : Set β).PairwiseDisjoint
      (fun b ↦ ({a : α | a ∈ S ∧ g a = b}.toFinset)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at ha1 ha2
    exact hne (ha1.2.symm.trans ha2.2)
  have hc := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj] at hc
  simpa only [Set.ncard_eq_toFinset_card'] using hc

/-- Summing boundary incidences over all vertices recovers the face length $d(f)$. -/
theorem sum_faceIncidenceCount_eq_faceLength [Fintype V] {G : SimpleGraph V}
    (R : G.RotationScheme) (f : Face R) :
    ∑ v ∈ Finset.univ, faceIncidenceCount R f v = faceLength R f := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine Quotient.inductionOn f (fun d₀ ↦ ?_)
  let F : Set G.Dart := {d : G.Dart | (⟦d⟧ : Face R) = ⟦d₀⟧}
  change ∑ v ∈ Finset.univ, {d : G.Dart | d ∈ F ∧ d.fst = v}.ncard = faceLength R ⟦d₀⟧
  rw [ncard_fiber_sum F (fun d : G.Dart ↦ d.fst), faceLength_mk]
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  let φ : Fin (R.faceLen d₀) → F := fun k ↦
    ⟨(R.facePerm ^ k.1) d₀, Quotient.sound ⟨-(k.1 : ℤ), by simp⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun k₁ k₂ h ↦ Fin.ext (R.pow_facePerm_inj_of_lt_faceLen hfin k₁.2 k₂.2
      (congrArg Subtype.val h)), fun ⟨d, hd⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := (Quotient.exact hd).symm.exists_nat_pow_eq
    refine ⟨⟨n % R.faceLen d₀, Nat.mod_lt n (R.faceLen_pos hfin)⟩, Subtype.ext ?_⟩
    exact (R.pow_facePerm_mod_faceLen hfin n).trans hn
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_fin] at hcard
  exact (Set.ncard_def F).trans ((Nat.card_coe_set_eq F).symm.trans hcard.symm)

/-- Summing boundary incidences of `v` over all faces equals the degree $d_G(v)$. -/
theorem sum_faceIncidenceCount_over_faces_eq_ncard_neighborSet [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] (v : V) :
    ∑ f ∈ Finset.univ, faceIncidenceCount R f v = (G.neighborSet v).ncard := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let Dv : Set G.Dart := {d : G.Dart | d.fst = v}
  have hfib : ∀ f : Face R,
      {d : G.Dart | (⟦d⟧ : Face R) = f ∧ d.fst = v} = {d : G.Dart | d ∈ Dv ∧ (⟦d⟧ : Face R) = f} :=
    fun _ ↦ Set.ext fun _ ↦ and_comm
  simp_rw [faceIncidenceCount, hfib]
  rw [ncard_fiber_sum Dv (fun d : G.Dart ↦ (⟦d⟧ : Face R))]
  let ψ : Dv → G.neighborSet v := fun d ↦ ⟨d.1.snd, d.2 ▸ d.1.adj⟩
  have hbij : Function.Bijective ψ :=
    ⟨fun d₁ d₂ h ↦ Subtype.ext (Dart.ext _ _ (Prod.ext (d₁.2.trans d₂.2.symm)
      (congrArg Subtype.val h))),
     fun ⟨w, hw⟩ ↦ ⟨⟨⟨(v, w), hw⟩, rfl⟩, rfl⟩⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ψ hbij)
  exact (Set.ncard_def Dv).trans ((Nat.card_coe_set_eq Dv).symm.trans
    (hcard.trans ((Nat.card_coe_set_eq (G.neighborSet v)).trans
      (Set.ncard_def (G.neighborSet v)).symm)))

end Faces

section SeparatingCyclesAndLevels

variable {V : Type*}

/-- A simple cycle `C` in `G` is *separating* if $G \setminus V(C)$ is disconnected (has at least
two connected components, i.e., is not `Preconnected`). -/
def IsSeparatingCycle (G : SimpleGraph V) (C : List V) : Prop :=
  G.IsClosedSeqWalk C ∧ C.Nodup ∧ 3 ≤ C.length ∧ ¬ (G.induce {v : V | v ∉ C}).Preconnected

/-- Characterization of `IsSeparatingCycle`. -/
lemma isSeparatingCycle_iff {G : SimpleGraph V} {C : List V} :
    IsSeparatingCycle G C ↔
      G.IsClosedSeqWalk C ∧ C.Nodup ∧ 3 ≤ C.length ∧
        ¬ (G.induce {v : V | v ∉ C}).Preconnected :=
  Iff.rfl

/-- A simple `7`-cycle `C` in `(G, R)` is *Jordan-separating* with respect to a Jordan side
coloring `χ` if both the `true`-side and `false`-side contain off-cycle darts starting outside
`C`. -/
def IsJordanSeparatingSevenCycle {G : SimpleGraph V} (R : G.RotationScheme)
    (C : List V) (χ : G.Dart → Bool) : Prop :=
  G.IsClosedSeqWalk C ∧ C.Nodup ∧ C.length = 7 ∧ IsCycleSide R C χ ∧
    (∃ u : V, u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ d.edge ∉ cycleEdgeSet C ∧ χ d = true) ∧
    (∃ w : V, w ∉ C ∧ ∃ d : G.Dart, d.fst = w ∧ d.edge ∉ cycleEdgeSet C ∧ χ d = false)

/-- Characterization of `IsJordanSeparatingSevenCycle`. -/
lemma isJordanSeparatingSevenCycle_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (C : List V) (χ : G.Dart → Bool) :
    IsJordanSeparatingSevenCycle R C χ ↔
      G.IsClosedSeqWalk C ∧ C.Nodup ∧ C.length = 7 ∧ IsCycleSide R C χ ∧
        (∃ u : V, u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ d.edge ∉ cycleEdgeSet C ∧ χ d = true) ∧
        (∃ w : V, w ∉ C ∧ ∃ d : G.Dart, d.fst = w ∧ d.edge ∉ cycleEdgeSet C ∧ χ d = false) :=
  Iff.rfl

private lemma cycleSide_eq_of_induce_walk {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) :
    ∀ {x y : {v : V | v ∉ C}} (_p : (G.induce {v : V | v ∉ C}).Walk x y)
      {d₁ d₂ : G.Dart}, d₁.fst = x.1 → d₂.fst = y.1 → χ d₁ = χ d₂
  | x, _, .nil, d₁, d₂, hd1, hd2 =>
    hχ.eq_of_fst_eq_of_not_mem (hd1.trans hd2.symm) (hd1.symm ▸ x.2)
  | x, _, .cons (v := z) hadj q, d₁, d₂, hd1, hd2 => by
    let e : G.Dart := ⟨(x.1, z.1), hadj⟩
    have he_not : e.edge ∉ cycleEdgeSet C := fun hmem ↦ x.2 (mem_of_mem_cycleEdgeSet hmem).1
    have h1 : χ d₁ = χ e := hχ.eq_of_fst_eq_of_not_mem hd1 (hd1.symm ▸ x.2)
    have h2 : χ e = χ e.symm := (hχ.2.1 e he_not).symm
    exact (h1.trans h2).trans (cycleSide_eq_of_induce_walk hχ q rfl hd2)

/-- Every Jordan-separating `7`-cycle in `(G, R)` is a graph-theoretic separating cycle of `G`. -/
theorem IsJordanSeparatingSevenCycle.isSeparatingCycle {G : SimpleGraph V}
    {R : G.RotationScheme} {C : List V} {χ : G.Dart → Bool}
    (hJ : IsJordanSeparatingSevenCycle R C χ) : IsSeparatingCycle G C := by
  rcases hJ with ⟨hcl, hnd, hlen, hχ, ⟨u, huC, du, hdu_fst, -, hdu_col⟩,
    ⟨w, hwC, dw, hdw_fst, -, hdw_col⟩⟩
  refine ⟨hcl, hnd, by omega, fun hpre ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨u, huC⟩ ⟨w, hwC⟩
  have heq := cycleSide_eq_of_induce_walk hχ p hdu_fst hdw_fst
  rw [hdu_col, hdw_col] at heq
  exact Bool.noConfusion heq

/-- A finite plane graph `(G, R)` is *Type 1* if $\delta(G) \ge 3$. -/
def IsTypeOnePlaneGraph [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) : Prop :=
  IsPlanarMap R ∧ 3 ≤ minDeg G

/-- Characterization of `IsTypeOnePlaneGraph`. -/
@[simp] lemma isTypeOnePlaneGraph_iff [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) :
    IsTypeOnePlaneGraph R ↔ IsPlanarMap R ∧ 3 ≤ minDeg G := Iff.rfl

/-- A finite plane graph `(G, R)` with outer face `f₀` is *Type 2* if $\delta(G) \ge 2$,
$d(f_0) = 7$, $V(f_0) \subsetneq V(G)$, and every `2`-vertex of `G` lies on `f₀`. -/
def IsTypeTwoPlaneGraph [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f₀ : Face R) : Prop :=
  IsPlanarMap R ∧ 2 ≤ minDeg G ∧ faceLength R f₀ = 7 ∧
    faceVertexSet R f₀ ⊂ Set.univ ∧
    ∀ v : V, (G.neighborSet v).ncard = 2 → v ∈ faceVertexSet R f₀

/-- Characterization of `IsTypeTwoPlaneGraph`. -/
lemma isTypeTwoPlaneGraph_iff [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f₀ : Face R) :
    IsTypeTwoPlaneGraph R f₀ ↔
      IsPlanarMap R ∧ 2 ≤ minDeg G ∧ faceLength R f₀ = 7 ∧
        faceVertexSet R f₀ ⊂ Set.univ ∧
        ∀ v : V, (G.neighborSet v).ncard = 2 → v ∈ faceVertexSet R f₀ := Iff.rfl

/-- Level `1` vertices: $V_1 := \{v \in V(G) \setminus T : d_G(v) \le 3\}$. -/
def levelOneSet (G : SimpleGraph V) (T : Set V) : Set V :=
  {v | v ∉ T ∧ (G.neighborSet v).ncard ≤ 3}

/-- Membership characterization for `levelOneSet`. -/
@[simp] lemma mem_levelOneSet_iff (G : SimpleGraph V) (T : Set V) (v : V) :
    v ∈ levelOneSet G T ↔ v ∉ T ∧ (G.neighborSet v).ncard ≤ 3 := Iff.rfl

/-- Level `2` vertices:
$V_2 := \{v \in V(G) \setminus (T \cup V_1) : d_{G \setminus V_1}(v) \le 3\}$. -/
def levelTwoSet (G : SimpleGraph V) (T : Set V) : Set V :=
  {v | v ∉ T ∧ v ∉ levelOneSet G T ∧ ({u ∈ G.neighborSet v | u ∉ levelOneSet G T}).ncard ≤ 3}

/-- Membership characterization for `levelTwoSet`. -/
@[simp] lemma mem_levelTwoSet_iff (G : SimpleGraph V) (T : Set V) (v : V) :
    v ∈ levelTwoSet G T ↔
      v ∉ T ∧ v ∉ levelOneSet G T ∧
        ({u ∈ G.neighborSet v | u ∉ levelOneSet G T}).ncard ≤ 3 := Iff.rfl

/-- Vertices of level at most `2`: $V_1 \cup V_2$. -/
def levelLeTwoSet (G : SimpleGraph V) (T : Set V) : Set V :=
  levelOneSet G T ∪ levelTwoSet G T

/-- Membership characterization for `levelLeTwoSet`. -/
@[simp] lemma mem_levelLeTwoSet_iff (G : SimpleGraph V) (T : Set V) (v : V) :
    v ∈ levelLeTwoSet G T ↔ v ∈ levelOneSet G T ∨ v ∈ levelTwoSet G T := Iff.rfl

/-- Level `3` vertices: $V_3 := \{v \in V(G) \setminus T : v \notin V_1 \cup V_2\}$. -/
def levelThreeSet (G : SimpleGraph V) (T : Set V) : Set V :=
  {v | v ∉ T ∧ v ∉ levelLeTwoSet G T}

/-- Membership characterization for `levelThreeSet`. -/
@[simp] lemma mem_levelThreeSet_iff (G : SimpleGraph V) (T : Set V) (v : V) :
    v ∈ levelThreeSet G T ↔ v ∉ T ∧ v ∉ levelLeTwoSet G T := Iff.rfl

/-- Level `4` vertices: $V_4 := T$. -/
def levelFourSet (_G : SimpleGraph V) (T : Set V) : Set V := T

/-- Membership characterization for `levelFourSet`. -/
@[simp] lemma mem_levelFourSet_iff (G : SimpleGraph V) (T : Set V) (v : V) :
    v ∈ levelFourSet G T ↔ v ∈ T := Iff.rfl

/-- Vertex `v` is incident with pairwise distinct faces on all of its outgoing darts. -/
def HasThreeDistinctFaces {G : SimpleGraph V} (R : G.RotationScheme) (v : V) : Prop :=
  ∀ d₁ d₂ : G.Dart, d₁.fst = v → d₂.fst = v → R.facePerm.SameCycle d₁ d₂ → d₁ = d₂

/-- Characterization of `HasThreeDistinctFaces`. -/
lemma hasThreeDistinctFaces_iff {G : SimpleGraph V} (R : G.RotationScheme) (v : V) :
    HasThreeDistinctFaces R v ↔
      ∀ d₁ d₂ : G.Dart, d₁.fst = v → d₂.fst = v → R.facePerm.SameCycle d₁ d₂ → d₁ = d₂ :=
  Iff.rfl

/-- At a `3`-vertex `v` incident with three distinct faces, the *face opposite* neighbor `w`
(`hadj : G.Adj v w`) is the unique face at `v` not incident with edge `s(v, w)`, namely the face
of `R.rot (R.rot ⟨(v, w), hadj⟩)`. -/
def oppositeFace {G : SimpleGraph V} (R : G.RotationScheme) {v w : V}
    (hadj : G.Adj v w) : Face R :=
  ⟦R.rot (R.rot ⟨(v, w), hadj⟩)⟧

/-- Definitional expansion of `oppositeFace`. -/
lemma oppositeFace_def {G : SimpleGraph V} (R : G.RotationScheme) {v w : V}
    (hadj : G.Adj v w) :
    oppositeFace R hadj = ⟦R.rot (R.rot ⟨(v, w), hadj⟩)⟧ := by rfl

private lemma rot_ne_self_of_two_le_deg [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) (hdeg : 2 ≤ (G.neighborSet d.fst).ncard) :
    R.rot d ≠ d := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  intro heq
  have hsub : G.neighborSet d.fst ⊆ {d.snd} := by
    intro u hu
    obtain ⟨k, hk⟩ :=
      (R.sameCycle_of_fst_eq (d₁ := d) (d₂ := ⟨(d.fst, u), hu⟩) rfl).exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (R.rot ^ m) d = d := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, heq]
    rw [hpow k] at hk
    exact Set.mem_singleton_iff.mpr (congrArg (fun z : G.Dart ↦ z.snd) hk).symm
  have hle := (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_singleton])
  omega

private lemma rot_sq_ne_self_of_three_le_deg [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) (hdeg : 3 ≤ (G.neighborSet d.fst).ncard) :
    R.rot (R.rot d) ≠ d := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  intro heq
  have hsub : G.neighborSet d.fst ⊆ {d.snd, (R.rot d).snd} := by
    intro u hu
    obtain ⟨k, hk⟩ :=
      (R.sameCycle_of_fst_eq (d₁ := d) (d₂ := ⟨(d.fst, u), hu⟩) rfl).exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (R.rot ^ m) d = d ∨ (R.rot ^ m) d = R.rot d := fun m ↦ by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl heq
    rcases hpow k with h | h <;> rw [h] at hk
    · exact Or.inl (congrArg (fun z : G.Dart ↦ z.snd) hk).symm
    · exact Or.inr (Set.mem_singleton_iff.mpr (congrArg (fun z : G.Dart ↦ z.snd) hk).symm)
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at hle
  omega

/-- `oppositeFace R hadj` is incident to `v` and contains neither dart of the edge `s(v, w)`. -/
theorem oppositeFace_spec [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) {v w : V}
    (hdeg : (G.neighborSet v).ncard = 3) (hv3 : HasThreeDistinctFaces R v)
    (hadj : G.Adj v w) :
    v ∈ faceVertexSet R (oppositeFace R hadj) ∧
      oppositeFace R hadj ≠ (⟦⟨(v, w), hadj⟩⟧ : Face R) ∧
      oppositeFace R hadj ≠ (⟦(⟨(v, w), hadj⟩ : G.Dart).symm⟧ : Face R) := by
  let d₀ : G.Dart := ⟨(v, w), hadj⟩
  let d₁ : G.Dart := R.rot d₀
  let d₂ : G.Dart := R.rot d₁
  have hd1_fst : d₁.fst = v := R.fst_rot d₀
  have hd2_fst : d₂.fst = v := (R.fst_rot d₁).trans hd1_fst
  have hd1_ne_d0 : d₁ ≠ d₀ :=
    rot_ne_self_of_two_le_deg R d₀ (by change 2 ≤ (G.neighborSet v).ncard; omega)
  have hd2_ne_d1 : d₂ ≠ d₁ := fun heq ↦ hd1_ne_d0 (R.rot.injective heq)
  have hd2_ne_d0 : d₂ ≠ d₀ :=
    rot_sq_ne_self_of_three_le_deg R d₀ (by change 3 ≤ (G.neighborSet v).ncard; omega)
  refine ⟨⟨d₂, rfl, hd2_fst⟩,
    fun heq ↦ hd2_ne_d0 (hv3 d₂ d₀ hd2_fst rfl (Quotient.exact heq)),
    fun heq ↦ ?_⟩
  have hsymm_eq : (⟦d₀.symm⟧ : Face R) = (⟦d₁⟧ : Face R) :=
    Quotient.sound ⟨(1 : ℤ), by simp [d₁]⟩
  rw [hsymm_eq] at heq
  exact hd2_ne_d1 (hv3 d₂ d₁ hd2_fst hd1_fst (Quotient.exact heq))

/-- Neighbor `w` of `v` is a *good neighbor* of `v` (with respect to boundary `T`) if `v` is a
`3`-vertex incident with three distinct faces, `w` has level at most `2`, and the face opposite
`w` at `v` is a `4`-face. -/
def IsGoodNeighbor {G : SimpleGraph V} (R : G.RotationScheme)
    (T : Set V) (v w : V) : Prop :=
  (G.neighborSet v).ncard = 3 ∧
    ∃ (_hv3 : HasThreeDistinctFaces R v) (hadj : G.Adj v w),
      w ∈ levelLeTwoSet G T ∧ faceLength R (oppositeFace R hadj) = 4

/-- Characterization of `IsGoodNeighbor`. -/
lemma isGoodNeighbor_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (T : Set V) (v w : V) :
    IsGoodNeighbor R T v w ↔
      (G.neighborSet v).ncard = 3 ∧
        ∃ (_hv3 : HasThreeDistinctFaces R v) (hadj : G.Adj v w),
          w ∈ levelLeTwoSet G T ∧ faceLength R (oppositeFace R hadj) = 4 :=
  Iff.rfl

/-- A vertex `v` is *good* (with respect to boundary `T`) if it has a good neighbor. -/
def IsGoodVertex {G : SimpleGraph V} (R : G.RotationScheme)
    (T : Set V) (v : V) : Prop :=
  ∃ w : V, IsGoodNeighbor R T v w

/-- Characterization of `IsGoodVertex`. -/
lemma isGoodVertex_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (T : Set V) (v : V) :
    IsGoodVertex R T v ↔ ∃ w : V, IsGoodNeighbor R T v w := Iff.rfl

end SeparatingCyclesAndLevels

section StructuralLemmas

variable {V : Type*}

private lemma rot_symm_ne_symm_of_two_le_minDeg [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (d : G.Dart) :
    R.rot d.symm ≠ d.symm :=
  rot_ne_self_of_two_le_deg R d.symm ((le_minDeg_iff G 2).mp hmin d.snd)

private lemma facePerm_pow_fst_ne_add_two [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (d : G.Dart) (k : ℕ) :
    ((R.facePerm ^ k) d).fst ≠ ((R.facePerm ^ (k + 2)) d).fst := by
  intro heq
  let d₀ := (R.facePerm ^ k) d
  have h2 : ((R.facePerm ^ (k + 2)) d).fst = (R.facePerm (R.facePerm d₀)).fst := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      pow_succ', Equiv.Perm.mul_apply]
  rw [R.fst_facePerm (R.facePerm d₀)] at h2
  have hsymm : R.facePerm d₀ = d₀.symm :=
    Dart.ext _ _ (Prod.ext (R.fst_facePerm d₀) (h2.symm.trans heq.symm))
  exact rot_symm_ne_symm_of_two_le_minDeg R hmin d₀ hsymm

private lemma facePerm_pow_adj {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) (k : ℕ) :
    G.Adj ((R.facePerm ^ k) d).fst ((R.facePerm ^ (k + 1)) d).fst := by
  have hfst : ((R.facePerm ^ (k + 1)) d).fst = ((R.facePerm ^ k) d).snd := by
    rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm _
  rw [hfst]; exact ((R.facePerm ^ k) d).adj

/-- In a `3`-cycle-free plane graph with minimum degree at least `2`, every face has length at
least `4`. -/
theorem four_le_faceLength_of_two_le_minDeg [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G) (f : Face R) :
    4 ≤ faceLength R f := by
  refine Quotient.inductionOn f (fun d ↦ ?_)
  rw [faceLength_mk]
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have hge3 : 3 ≤ R.faceLen d :=
    R.three_le_faceLen_of_rot_ne hfin (rot_symm_ne_symm_of_two_le_minDeg R hmin d)
  by_contra hlt
  have heq3 : R.faceLen d = 3 := by omega
  have h23 : G.Adj ((R.facePerm ^ 2) d).fst ((R.facePerm ^ 3) d).fst := facePerm_pow_adj R d 2
  rw [← heq3, R.pow_faceLen_facePerm hfin] at h23
  exact h3.not_adj_of_adj (facePerm_pow_adj R d 0) (facePerm_pow_adj R d 1) h23.symm

/-- In a short-odd-cycle-free plane graph with minimum degree at least `2`, no face has length `5`,
so every face has length `4` or at least `6`. -/
theorem faceLength_ne_five_of_noShortOddCycles [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G) (f : Face R) :
    faceLength R f ≠ 5 ∧ (faceLength R f = 4 ∨ 6 ≤ faceLength R f) := by
  have hge4 := four_le_faceLength_of_two_le_minDeg R hmin hodd.1 f
  have hne5 : faceLength R f ≠ 5 := by
    refine Quotient.inductionOn f (fun d h5 ↦ ?_)
    rw [faceLength_mk] at h5
    have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
    let v : ℕ → V := fun k ↦ ((R.facePerm ^ k) d).fst
    have hv5 : v 5 = v 0 := by dsimp [v]; rw [← h5, R.pow_faceLen_facePerm hfin]; simp
    have hv6 : v 6 = v 1 := by
      dsimp [v]
      rw [show 6 = 1 + 5 by omega, pow_add, Equiv.Perm.mul_apply, ← h5,
        R.pow_faceLen_facePerm hfin]
    have hadj : ∀ k, G.Adj (v k) (v (k + 1)) := facePerm_pow_adj R d
    have hsp : ∀ k, v k ≠ v (k + 2) := facePerm_pow_fst_ne_add_two R hmin d
    have hnd : [v 0, v 1, v 2, v 3, v 4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true, not_or]
      exact ⟨⟨(hadj 0).ne, hsp 0, fun h ↦ hsp 3 (hv5 ▸ h.symm), fun h ↦ (hadj 4).ne (hv5 ▸ h.symm)⟩,
        ⟨(hadj 1).ne, hsp 1, fun h ↦ hsp 4 (hv6 ▸ h.symm)⟩,
        ⟨(hadj 2).ne, hsp 2⟩, (hadj 3).ne⟩
    exact (noFiveCycle_iff_not_exists_vertices G).mp hodd.2
      ⟨v 0, v 1, v 2, v 3, v 4, hnd, hadj 0, hadj 1, hadj 2, hadj 3, hv5 ▸ hadj 4⟩
  exact ⟨hne5, by omega⟩

private lemma faceWalk_eq_of_faceLen_eq_four {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) (hlen : R.faceLen d = 4) :
    R.faceWalk d =
      [d.fst, ((R.facePerm ^ 1) d).fst, ((R.facePerm ^ 2) d).fst, ((R.facePerm ^ 3) d).fst] := by
  apply List.ext_getElem
  · simp [R.length_faceWalk, hlen]
  · intro i hi1 _
    rw [R.getElem_faceWalk d hi1]
    have hi4 : i < 4 := by rw [R.length_faceWalk, hlen] at hi1; exact hi1
    interval_cases i <;> rfl

private lemma faceWalk_eq_of_faceLen_eq_seven {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) (hlen : R.faceLen d = 7) :
    R.faceWalk d =
      [d.fst, ((R.facePerm ^ 1) d).fst, ((R.facePerm ^ 2) d).fst, ((R.facePerm ^ 3) d).fst,
       ((R.facePerm ^ 4) d).fst, ((R.facePerm ^ 5) d).fst, ((R.facePerm ^ 6) d).fst] := by
  apply List.ext_getElem
  · simp [R.length_faceWalk, hlen]
  · intro i hi1 _
    rw [R.getElem_faceWalk d hi1]
    have hi7 : i < 7 := by rw [R.length_faceWalk, hlen] at hi1; exact hi1
    interval_cases i <;> rfl

/-- Every `4`-face walk in a plane graph with minimum degree at least `2` has no duplicate
vertices. -/
theorem faceWalk_nodup_of_faceLength_eq_four [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (d : G.Dart) (hlen : R.faceLen d = 4) :
    (R.faceWalk d).Nodup := by
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  let v : ℕ → V := fun k ↦ ((R.facePerm ^ k) d).fst
  have hv4 : v 4 = v 0 := by dsimp [v]; rw [← hlen, R.pow_faceLen_facePerm hfin]; simp
  have hadj : ∀ k, G.Adj (v k) (v (k + 1)) := facePerm_pow_adj R d
  have hsp : ∀ k, v k ≠ v (k + 2) := facePerm_pow_fst_ne_add_two R hmin d
  rw [faceWalk_eq_of_faceLen_eq_four R d hlen]
  change [v 0, v 1, v 2, v 3].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true, not_or]
  exact ⟨⟨(hadj 0).ne, hsp 0, fun h ↦ (hadj 3).ne (hv4 ▸ h.symm)⟩,
    ⟨(hadj 1).ne, hsp 1⟩, (hadj 2).ne⟩

/-- Every `7`-face walk in a `3`-cycle-free plane graph with minimum degree at least `2` has no
duplicate vertices. -/
theorem faceWalk_nodup_of_faceLength_eq_seven [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G) (d : G.Dart)
    (hlen : R.faceLen d = 7) :
    (R.faceWalk d).Nodup := by
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  let v : ℕ → V := fun k ↦ ((R.facePerm ^ k) d).fst
  have hper : ∀ m : ℕ, v (m + 7) = v m := fun m ↦ by
    dsimp [v]; rw [pow_add, Equiv.Perm.mul_apply, ← hlen, R.pow_faceLen_facePerm hfin]
  have hadj : ∀ k, G.Adj (v k) (v (k + 1)) := facePerm_pow_adj R d
  have hsp : ∀ k, v k ≠ v (k + 2) := facePerm_pow_fst_ne_add_two R hmin d
  have htri : ∀ k, v k ≠ v (k + 3) := fun k heq ↦
    h3.not_adj_of_adj (hadj k) (hadj (k + 1)) (heq ▸ (hadj (k + 2)).symm)
  rw [faceWalk_eq_of_faceLen_eq_seven R d hlen]
  change [v 0, v 1, v 2, v 3, v 4, v 5, v 6].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true, not_or]
  exact ⟨⟨(hadj 0).ne, hsp 0, htri 0, fun h ↦ htri 4 (hper 0 ▸ h.symm),
      fun h ↦ hsp 5 (hper 0 ▸ h.symm), fun h ↦ (hadj 6).ne (hper 0 ▸ h.symm)⟩,
    ⟨(hadj 1).ne, hsp 1, htri 1, fun h ↦ htri 5 (hper 1 ▸ h.symm),
      fun h ↦ hsp 6 (hper 1 ▸ h.symm)⟩,
    ⟨(hadj 2).ne, hsp 2, htri 2, fun h ↦ htri 6 (hper 2 ▸ h.symm)⟩,
    ⟨(hadj 3).ne, hsp 3, htri 3⟩, ⟨(hadj 4).ne, hsp 4⟩, (hadj 5).ne⟩

/-- At a good vertex `v` with good neighbor `w`, `v` has three distinct neighbors `v₁, v₂, w` and
a non-neighbor `w'` forming the opposite `4`-face `(v, v₂, w', v₁)`. -/
theorem exists_fourFace_nonneighbor_of_isGoodNeighbor [Finite V] [Nonempty V]
    {G : SimpleGraph V} (R : G.RotationScheme) {T : Set V} {v w : V}
    (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G) (hgood : IsGoodNeighbor R T v w) :
    ∃ v₁ v₂ w' : V,
      [v, v₁, v₂, w, w'].Nodup ∧
      G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v w ∧
      G.Adj v₁ w' ∧ G.Adj v₂ w' ∧ ¬ G.Adj v w' ∧
      G.neighborSet v ⊆ {v₁, v₂, w} ∧
      ∃ d : G.Dart, d.fst = v ∧ R.faceLen d = 4 ∧
        R.faceWalk d = [v, v₂, w', v₁] ∧
        ∀ hadj : G.Adj v w, (⟦d⟧ : Face R) = oppositeFace R hadj := by
  rcases hgood with ⟨hdeg, _, hadj, _, hf_len⟩
  let d₃ : G.Dart := ⟨(v, w), hadj⟩
  let d₁ : G.Dart := R.rot d₃
  let d₂ : G.Dart := R.rot d₁
  let v₁ : V := d₁.snd
  let v₂ : V := d₂.snd
  have hd1_fst : d₁.fst = v := R.fst_rot d₃
  have hd2_fst : d₂.fst = v := (R.fst_rot d₁).trans hd1_fst
  have hv1_adj : G.Adj v v₁ := hd1_fst ▸ d₁.adj
  have hv2_adj : G.Adj v v₂ := hd2_fst ▸ d₂.adj
  have hd1_ne_d3 : d₁ ≠ d₃ :=
    rot_ne_self_of_two_le_deg R d₃ (by change 2 ≤ (G.neighborSet v).ncard; omega)
  have hd2_ne_d1 : d₂ ≠ d₁ := fun heq ↦ hd1_ne_d3 (R.rot.injective heq)
  have hd2_ne_d3 : d₂ ≠ d₃ :=
    rot_sq_ne_self_of_three_le_deg R d₃ (by change 3 ≤ (G.neighborSet v).ncard; omega)
  have hv1_ne_w : v₁ ≠ w := fun h ↦ hd1_ne_d3 (Dart.ext _ _ (Prod.ext hd1_fst h))
  have hv2_ne_v1 : v₂ ≠ v₁ := fun h ↦
    hd2_ne_d1 (Dart.ext _ _ (Prod.ext (hd2_fst.trans hd1_fst.symm) h))
  have hv2_ne_w : v₂ ≠ w := fun h ↦ hd2_ne_d3 (Dart.ext _ _ (Prod.ext hd2_fst h))
  have hsub_nb : ({v₁, v₂, w} : Set V) ⊆ G.neighborSet v := by
    rintro u (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({v₁, v₂, w} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hv2_ne_w]
    · simp [hv1_ne_w, hv2_ne_v1.symm]
  have hnb_eq : G.neighborSet v = {v₁, v₂, w} :=
    (Set.eq_of_subset_of_ncard_le hsub_nb (by omega)).symm
  have hrot_d2 : R.rot d₂ = d₃ := by
    have hfst : (R.rot d₂).fst = v := (R.fst_rot d₂).trans hd2_fst
    have hmem : (R.rot d₂).snd ∈ ({v₁, v₂, w} : Set V) := hnb_eq ▸ (hfst ▸ (R.rot d₂).adj)
    rcases hmem with h1 | h2 | h3'
    · exact (hd2_ne_d3 (R.rot.injective
        (Dart.ext _ _ (Prod.ext (hfst.trans hd1_fst.symm) h1)))).elim
    · exact (hd2_ne_d1 (R.rot.injective
        (Dart.ext _ _ (Prod.ext (hfst.trans hd2_fst.symm) h2)))).elim
    · exact Dart.ext _ _ (Prod.ext hfst h3')
  have hfin : R.HasFiniteFace d₂ := R.hasFiniteFace_of_finite d₂
  let e1 : G.Dart := R.facePerm d₂
  let e2 : G.Dart := R.facePerm e1
  let e3 : G.Dart := R.facePerm e2
  let w' : V := e1.snd
  have he1_fst : e1.fst = v₂ := R.fst_facePerm d₂
  have he2_fst : e2.fst = w' := R.fst_facePerm e1
  have he3_symm : e3.symm = d₁ := by
    apply R.rot.injective
    have hpow4 : (R.facePerm ^ 4) d₂ = d₂ := by rw [← hf_len]; exact R.pow_faceLen_facePerm hfin
    have hfp : R.rot e3.symm = (R.facePerm ^ 4) d₂ := by
      change R.facePerm e3 = (R.facePerm ^ 4) d₂
      simp [e3, e2, e1, pow_succ', Equiv.Perm.mul_apply]
    exact hfp.trans hpow4
  have he3_eq : e3 = d₁.symm := by rw [← he3_symm, Dart.symm_symm]
  have he3_fst : e3.fst = v₁ := by rw [he3_eq]; rfl
  have he2_snd : e2.snd = v₁ := (R.fst_facePerm e2).symm.trans he3_fst
  have hv2_w' : G.Adj v₂ w' := he1_fst ▸ e1.adj
  have hw'_v1 : G.Adj w' v₁ := he2_fst ▸ (he2_snd ▸ e2.adj)
  have hwalk : R.faceWalk d₂ = [v, v₂, w', v₁] := by
    have h3' : ((R.facePerm ^ 3) d₂).fst = v₁ := by
      have : (R.facePerm ^ 3) d₂ = e3 := by simp [e3, e2, e1, pow_succ', Equiv.Perm.mul_apply]
      rw [this]; exact he3_fst
    rw [faceWalk_eq_of_faceLen_eq_four R d₂ hf_len, hd2_fst, pow_one, he1_fst,
      pow_two, Equiv.Perm.mul_apply, he2_fst, h3']
  have hwalk_nd : [v, v₂, w', v₁].Nodup :=
    hwalk ▸ faceWalk_nodup_of_faceLength_eq_four R hmin d₂ hf_len
  have hnadj : ¬ G.Adj v w' := h3.not_adj_of_adj hv1_adj hw'_v1.symm
  have hw'_ne_w : w' ≠ w := fun h ↦ hnadj (h ▸ hadj)
  have hnd5 : [v, v₁, v₂, w, w'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, not_or] at hwalk_nd ⊢
    rcases hwalk_nd with ⟨⟨hv_v2, hv_w', hv_v1⟩, ⟨hv2_w', hv2_v1'⟩, hw'_v1'⟩
    exact ⟨⟨hv_v1, hv_v2, hadj.ne, hv_w'⟩, ⟨Ne.symm hv2_v1', hv1_ne_w, Ne.symm hw'_v1'⟩,
      ⟨hv2_ne_w, hv2_w'⟩, hw'_ne_w.symm⟩
  refine ⟨v₁, v₂, w', hnd5, hv1_adj, hv2_adj, hadj, hw'_v1.symm, hv2_w', hnadj,
    hnb_eq.subset, d₂, hd2_fst, hf_len, hwalk, fun _ ↦ rfl⟩

/-- Contracting the diagonal `s(v, w')` across a `4`-face `(v, v₂, w', v₁)` in a finite genus-`0`
planar map preserves `IsPlanarMap`. -/
theorem exists_isPlanarMap_contractEdge_fourFace [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) {v v₁ w' v₂ : V}
    (hne_vw' : v ≠ w') (hnadj : ¬ G.Adj v w') {d : G.Dart} (hlen : R.faceLen d = 4)
    (hwalk : R.faceWalk d = [v, v₂, w', v₁]) :
    ∃ R' : (G.contractEdge s(v, w')).RotationScheme, IsPlanarMap R' := by
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have hget : ∀ (i : ℕ) (hi : i < 4),
      ((R.facePerm ^ i) d).fst = ([v, v₂, w', v₁])[i]'(by simp; omega) := fun i hi ↦ by
    have hi' : i < (R.faceWalk d).length := by rw [R.length_faceWalk, hlen]; exact hi
    have h1 := R.getElem_faceWalk d hi'
    simp only [hwalk] at h1; exact h1.symm
  let d1 : G.Dart := (R.facePerm ^ 3) d
  let d2 : G.Dart := R.facePerm d
  have hd1_snd : d1.snd = v := by
    have h2 : R.facePerm d1 = d := by
      have hp : R.facePerm ((R.facePerm ^ 3) d) = (R.facePerm ^ 4) d :=
        (Equiv.Perm.mul_apply R.facePerm (R.facePerm ^ 3) d).symm.trans
          (congrArg (fun p : Equiv.Perm G.Dart ↦ p d) (pow_succ' R.facePerm 3).symm)
      change R.facePerm ((R.facePerm ^ 3) d) = d
      rw [hp, ← hlen, R.pow_faceLen_facePerm hfin]
    rw [← R.fst_facePerm d1, h2]; exact hget 0 (by omega)
  have hd2_snd : d2.snd = w' := by
    have h2 : R.facePerm d2 = (R.facePerm ^ 2) d := by
      change R.facePerm (R.facePerm d) = (R.facePerm ^ 2) d; rw [pow_two, Equiv.Perm.mul_apply]
    rw [← R.fst_facePerm d2, h2]; exact hget 2 (by omega)
  have hcyc : R.facePerm.SameCycle d1 d2 :=
    (Equiv.Perm.SameCycle.symm ⟨(3 : ℤ), rfl⟩).trans ⟨(1 : ℤ), rfl⟩
  have hne' : d1.snd ≠ d2.snd := by rw [hd1_snd, hd2_snd]; exact hne_vw'
  have hnadj' : ¬ G.Adj d1.snd d2.snd := by rw [hd1_snd, hd2_snd]; exact hnadj
  have hP_add : IsPlanarMap (addFaceChordRot R d1 d2 hne' hnadj') :=
    addFaceChordRot_isPlanarMap hP d1 d2 hne' hnadj' hcyc
  have hadj_add : (addEdgeGraph G d1.snd d2.snd).Adj d1.snd d2.snd :=
    (addEdgeGraph_adj_iff G hne' d1.snd d2.snd).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨R_add_c, hP_add_c, -⟩ := exists_isPlanarMap_contractEdge hP_add hadj_add
  revert R_add_c hP_add_c; rw [hd1_snd, hd2_snd]; intro R_add_c hP_add_c
  have hceq : (addEdgeGraph G v w').contractEdge s(v, w') = G.contractEdge s(v, w') := by
    ext c₁ c₂
    simp only [contractEdge_adj_iff, addEdgeGraph_adj_iff G hne_vw']
    constructor
    · rintro ⟨hcne, x, y, hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx, hy⟩
      · exact ⟨hcne, x, y, hadj, hx, hy⟩
      · exact (hcne (hx.symm.trans ((contractProj_eq_iff.mpr (Or.inr rfl)).trans hy))).elim
      · exact (hcne (hx.symm.trans ((contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)).trans hy))).elim
    · rintro ⟨hcne, x, y, hadj, hx, hy⟩; exact ⟨hcne, x, y, Or.inl hadj, hx, hy⟩
  let iso := isoOfEq hceq
  exact ⟨iso.mapRotationScheme R_add_c, iso.isPlanarMap_mapRotationScheme.mpr hP_add_c⟩

/-- Contracting `s(v, w')` across a `4`-face `(v, v₁, w', v₂)` in a short-odd-cycle-free graph
produces no `3`-cycles. -/
theorem noThreeCycle_contractEdge_fourFace {G : SimpleGraph V}
    (hodd : NoShortOddCycles G) {v v₁ w' : V} (hv1 : G.Adj v v₁) (hw1 : G.Adj v₁ w')
    (hne : v ≠ w') :
    NoThreeCycle (G.contractEdge s(v, w')) := by
  rw [noThreeCycle_iff_not_exists_adj]
  rintro ⟨c₁, c₂, c₃, h12, h23, h13⟩
  let π := contractProj s(v, w')
  let c₀ : Quotient (edgeSetoid s(v, w')) := π v
  have hπ_w' : π w' = c₀ := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hπ_eq_c0 : ∀ z : V, π z = c₀ ↔ z = v ∨ z = w' := fun z ↦ by
    rw [contractProj_eq_iff, Sym2.eq_iff]
    refine ⟨by rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hrep_out : ∀ {c : Quotient (edgeSetoid s(v, w'))}, c ≠ c₀ →
      ∃ z : V, z ≠ v ∧ z ≠ w' ∧ π z = c := fun {c} hc ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    exact ⟨z, fun h ↦ hc (by subst h; rfl), fun h ↦ hc (by subst h; exact hπ_w'), rfl⟩
  have hlift : ∀ {a x : V}, x ≠ v → x ≠ w' → π a = π x → a = x := fun hxv hxw ha ↦ by
    rcases contractProj_eq_iff.mp ha with h | hp
    · exact h
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hadj_out : ∀ {x y : V}, x ≠ v → x ≠ w' → y ≠ v → y ≠ w' →
      (G.contractEdge s(v, w')).Adj (π x) (π y) → G.Adj x y := by
    intro x y hxv hxw hyv hyw hadj
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    rwa [← hlift hxv hxw ha, ← hlift hyv hyw hb]
  have hadj_c0 : ∀ {x : V}, x ≠ v → x ≠ w' →
      (G.contractEdge s(v, w')).Adj c₀ (π x) → G.Adj v x ∨ G.Adj w' x := by
    intro x hxv hxw hadj
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    obtain rfl := hlift hxv hxw hb
    rcases (hπ_eq_c0 a).mp ha with rfl | rfl
    · exact Or.inl hab
    · exact Or.inr hab
  have h5_case : ∀ {x y : V}, x ≠ v → x ≠ w' → y ≠ v → y ≠ w' →
      G.Adj v x → G.Adj x y → G.Adj y w' → False := by
    intro x y hxv hxw hyv hyw hvx hxy hyw'
    have hv1_x : v₁ ≠ x := fun h ↦ hodd.1.not_adj_of_adj hxy hyw' (h ▸ hw1)
    have hv1_y : v₁ ≠ y := fun h ↦ hodd.1.not_adj_of_adj hvx hxy (h ▸ hv1)
    have hnd : [v, x, y, w', v₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true, not_or]
      exact ⟨⟨hxv.symm, hyv.symm, hne, hv1.ne⟩, ⟨hxy.ne, hxw, hv1_x.symm⟩,
        ⟨hyw, hv1_y.symm⟩, hw1.ne.symm⟩
    exact (noFiveCycle_iff_not_exists_vertices G).mp hodd.2
      ⟨v, x, y, w', v₁, hnd, hvx, hxy, hyw', hw1.symm, hv1.symm⟩
  have htwo_case : ∀ {a b c : Quotient (edgeSetoid s(v, w'))},
      a = c₀ → (G.contractEdge s(v, w')).Adj a b → (G.contractEdge s(v, w')).Adj b c →
      (G.contractEdge s(v, w')).Adj a c → False := by
    intro a b c ha hab hbc hac
    subst ha
    obtain ⟨x, hxv, hxw, rfl⟩ := hrep_out hab.ne.symm
    obtain ⟨y, hyv, hyw, rfl⟩ := hrep_out hac.ne.symm
    have hxy : G.Adj x y := hadj_out hxv hxw hyv hyw hbc
    rcases hadj_c0 hxv hxw hab with hvx | hw'x <;> rcases hadj_c0 hyv hyw hac with hvy | hw'y
    · exact hodd.1.not_adj_of_adj hvx hxy hvy
    · exact h5_case hxv hxw hyv hyw hvx hxy hw'y.symm
    · exact h5_case hyv hyw hxv hxw hvy hxy.symm hw'x.symm
    · exact hodd.1.not_adj_of_adj hw'x hxy hw'y
  by_cases hc1 : c₁ = c₀
  · exact htwo_case hc1 h12 h23 h13
  · by_cases hc2 : c₂ = c₀
    · exact htwo_case hc2 h23 h13.symm h12.symm
    · by_cases hc3 : c₃ = c₀
      · exact htwo_case hc3 h13.symm h12 h23.symm
      · obtain ⟨x₁, hx1v, hx1w, rfl⟩ := hrep_out hc1
        obtain ⟨x₂, hx2v, hx2w, rfl⟩ := hrep_out hc2
        obtain ⟨x₃, hx3v, hx3w, rfl⟩ := hrep_out hc3
        exact hodd.1.not_adj_of_adj
          (hadj_out hx1v hx1w hx2v hx2w h12)
          (hadj_out hx2v hx2w hx3v hx3w h23)
          (hadj_out hx1v hx1w hx3v hx3w h13)

/-- Any vertex `v` of level at most `2` (with $T = \emptyset$) has at most `3` neighbors of degree
at least `4`. -/
theorem ncard_four_le_neighbors_le_three_of_mem_levelLeTwoSet [Finite V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ levelLeTwoSet G ∅) :
    ({u ∈ G.neighborSet v | 4 ≤ (G.neighborSet u).ncard}).ncard ≤ 3 := by
  rcases hv with hv1 | hv2
  · have hsub : {u ∈ G.neighborSet v | 4 ≤ (G.neighborSet u).ncard} ⊆ G.neighborSet v :=
      fun _ h ↦ h.1
    exact (Set.ncard_le_ncard hsub).trans hv1.2
  · have hsub : {u ∈ G.neighborSet v | 4 ≤ (G.neighborSet u).ncard} ⊆
        {u ∈ G.neighborSet v | u ∉ levelOneSet G ∅} := by
      intro u hu
      refine ⟨hu.1, ?_⟩
      rw [mem_levelOneSet_iff]
      intro ⟨_, hle⟩
      exact absurd hle (by have := hu.2; omega)
    exact (Set.ncard_le_ncard hsub).trans hv2.2.2

/-- At a `3`-vertex `v` incident with three distinct faces, `oppositeFace R hadj` is the unique
face incident with `v` containing no dart of the edge `s(v, w)`. -/
theorem oppositeFace_unique_spec [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) {v w : V}
    (hdeg : (G.neighborSet v).ncard = 3) (hv3 : HasThreeDistinctFaces R v)
    (hadj : G.Adj v w) :
    (v ∈ faceVertexSet R (oppositeFace R hadj) ∧
      ∀ d : G.Dart, (⟦d⟧ : Face R) = oppositeFace R hadj → d.edge ≠ s(v, w)) ∧
    ∀ f : Face R,
      (v ∈ faceVertexSet R f ∧ ∀ d : G.Dart, (⟦d⟧ : Face R) = f → d.edge ≠ s(v, w)) →
      f = oppositeFace R hadj := by
  obtain ⟨hv_mem, hne0, hne_symm⟩ := oppositeFace_spec R hdeg hv3 hadj
  let d₀ : G.Dart := ⟨(v, w), hadj⟩
  let d₁ : G.Dart := R.rot d₀
  let d₂ : G.Dart := R.rot d₁
  have hd1_fst : d₁.fst = v := R.fst_rot d₀
  have hd2_fst : d₂.fst = v := (R.fst_rot d₁).trans hd1_fst
  have hd1_ne_d0 : d₁ ≠ d₀ :=
    rot_ne_self_of_two_le_deg R d₀ (by change 2 ≤ (G.neighborSet v).ncard; omega)
  have hd2_ne_d1 : d₂ ≠ d₁ := fun heq ↦ hd1_ne_d0 (R.rot.injective heq)
  have hd2_ne_d0 : d₂ ≠ d₀ :=
    rot_sq_ne_self_of_three_le_deg R d₀ (by change 3 ≤ (G.neighborSet v).ncard; omega)
  refine ⟨⟨hv_mem, fun d hd he ↦ ?_⟩, fun f ⟨⟨d, hdf, hd_fst⟩, hno⟩ ↦ ?_⟩
  · rcases (dart_edge_eq_iff d d₀).mp he with rfl | rfl
    · exact hne0 hd.symm
    · exact hne_symm hd.symm
  · have hsub_nb : ({d₀.snd, d₁.snd, d₂.snd} : Set V) ⊆ G.neighborSet v := by
      rintro u (rfl | rfl | rfl)
      · exact hadj
      · exact hd1_fst ▸ d₁.adj
      · exact hd2_fst ▸ d₂.adj
    have h01 : d₀.snd ≠ d₁.snd := fun h ↦ hd1_ne_d0 (Dart.ext _ _ (Prod.ext hd1_fst h.symm))
    have h02 : d₀.snd ≠ d₂.snd := fun h ↦ hd2_ne_d0 (Dart.ext _ _ (Prod.ext hd2_fst h.symm))
    have h12 : d₁.snd ≠ d₂.snd := fun h ↦
      hd2_ne_d1 (Dart.ext _ _ (Prod.ext (hd2_fst.trans hd1_fst.symm) h.symm))
    have hc3 : ({d₀.snd, d₁.snd, d₂.snd} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [h12]
      · simp [h01, h02]
    have hnb_eq : G.neighborSet v = {d₀.snd, d₁.snd, d₂.snd} :=
      (Set.eq_of_subset_of_ncard_le hsub_nb (by omega)).symm
    have hmem : d.snd ∈ ({d₀.snd, d₁.snd, d₂.snd} : Set V) := hnb_eq ▸ (hd_fst ▸ d.adj)
    rcases hmem with hs0 | hs1 | hs2
    · have hd_eq : d = d₀ := Dart.ext _ _ (Prod.ext hd_fst hs0)
      exact (hno d hdf (hd_eq ▸ rfl)).elim
    · have hd_eq : d = d₁ := Dart.ext _ _ (Prod.ext (hd_fst.trans hd1_fst.symm) hs1)
      have hsymm_f : (⟦d₀.symm⟧ : Face R) = f := by
        rw [← hdf, hd_eq]
        exact Quotient.sound ⟨(1 : ℤ), by simp [d₁]⟩
      exact (hno d₀.symm hsymm_f d₀.edge_symm).elim
    · have hd_eq : d = d₂ := Dart.ext _ _ (Prod.ext (hd_fst.trans hd2_fst.symm) hs2)
      rw [← hdf, hd_eq, oppositeFace_def]

/-- In a graph `G` with no `3`-cycles and no `5`-cycles, every simple `7`-cycle `C` is chordless:
any edge of `G` between two vertices of `C` is a cycle edge of `C`. -/
theorem sevenCycle_no_chord_of_noShortOddCycles {G : SimpleGraph V}
    (hodd : NoShortOddCycles G) {C : List V} (hcl : G.IsClosedSeqWalk C)
    (hnd : C.Nodup) (hlen : C.length = 7) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hadj : G.Adj u v) :
    s(u, v) ∈ cycleEdgeSet C := by
  let c : ℕ → V := fun k ↦ C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega))
  have hc_per : ∀ k : ℕ, c (k + 7) = c k := fun k ↦ by simp [c, Nat.add_mod_right]
  have hc_inj : ∀ {a b : ℕ}, a % 7 ≠ b % 7 → c a ≠ c b := fun h heq ↦
    h (by simpa [hlen] using hnd.getElem_inj_iff.mp heq)
  have hpair_mem : ∀ k : ℕ, (c k, c (k + 1)) ∈ cycleOrderedPairs C := fun k ↦ by
    refine ⟨k % 7, by rw [hlen]; exact Nat.mod_lt k (by omega), Prod.ext rfl ?_⟩
    dsimp only [c]
    congr 1
    rw [hlen, Nat.add_mod (k % 7) 1 7, Nat.mod_mod, ← Nat.add_mod]
  have hadj_step : ∀ k : ℕ, G.Adj (c k) (c (k + 1)) := fun k ↦
    cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hpair_mem k, rfl⟩
  have hstep_mem : ∀ k : ℕ, s(c k, c (k + 1)) ∈ cycleEdgeSet C := fun k ↦
    ⟨_, hpair_mem k, rfl⟩
  have hnot_dist2 : ∀ k : ℕ, ¬ G.Adj (c k) (c (k + 2)) := fun k ↦
    hodd.1.not_adj_of_adj (hadj_step k) (hadj_step (k + 1))
  have hnot_dist3 : ∀ k : ℕ, ¬ G.Adj (c k) (c (k + 3)) := fun k h3 ↦ by
    have hnd5 : [c k, c (k + 3), c (k + 4), c (k + 5), c (k + 6)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true, not_or]
      exact ⟨⟨hc_inj (by omega), hc_inj (by omega), hc_inj (by omega), hc_inj (by omega)⟩,
        ⟨hc_inj (by omega), hc_inj (by omega), hc_inj (by omega)⟩,
        ⟨hc_inj (by omega), hc_inj (by omega)⟩, hc_inj (by omega)⟩
    have h60 : G.Adj (c (k + 6)) (c k) := by
      have h := hadj_step (k + 6)
      rwa [show k + 6 + 1 = k + 7 by omega, hc_per k] at h
    exact (noFiveCycle_iff_not_exists_vertices G).mp hodd.2
      ⟨c k, c (k + 3), c (k + 4), c (k + 5), c (k + 6), hnd5,
        h3, hadj_step (k + 3), hadj_step (k + 4), hadj_step (k + 5), h60⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hi7 : i < 7 := hlen ▸ hi
  have hj7 : j < 7 := hlen ▸ hj
  have hci : C[i] = c i := by simp [c, Nat.mod_eq_of_lt hi7]
  have hcj : C[j] = c j := by simp [c, Nat.mod_eq_of_lt hj7]
  rw [hci, hcj] at hadj ⊢
  have hmod_eq : ∀ {a b : ℕ}, a % 7 = b % 7 → c a = c b := fun h ↦ by simp [c, h]
  rcases (show (j + 7 - i) % 7 = 0 ∨ (j + 7 - i) % 7 = 1 ∨ (j + 7 - i) % 7 = 2 ∨
      (j + 7 - i) % 7 = 3 ∨ (j + 7 - i) % 7 = 4 ∨ (j + 7 - i) % 7 = 5 ∨
      (j + 7 - i) % 7 = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact (hadj.ne (hmod_eq (by omega))).elim
  · rw [hmod_eq (show j % 7 = (i + 1) % 7 by omega)]; exact hstep_mem i
  · rw [hmod_eq (show j % 7 = (i + 2) % 7 by omega)] at hadj; exact (hnot_dist2 i hadj).elim
  · rw [hmod_eq (show j % 7 = (i + 3) % 7 by omega)] at hadj; exact (hnot_dist3 i hadj).elim
  · rw [hmod_eq (show i % 7 = (j + 3) % 7 by omega)] at hadj; exact (hnot_dist3 j hadj.symm).elim
  · rw [hmod_eq (show i % 7 = (j + 2) % 7 by omega)] at hadj; exact (hnot_dist2 j hadj.symm).elim
  · rw [hmod_eq (show i % 7 = (j + 1) % 7 by omega), Sym2.eq_swap]; exact hstep_mem j

end StructuralLemmas

end Papers.arxiv_2208_02228
