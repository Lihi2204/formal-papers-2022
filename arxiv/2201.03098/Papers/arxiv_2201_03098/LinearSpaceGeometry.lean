module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Papers.arxiv_2201_03098.ChromaticAlgebra

/-!
# Linear Spaces, Parallelisms, and Affine Lyndon Geometries (`arxiv-2201.03098`, Section 8)

Formalizes the first part of Section 8 (`Algebras \mathfrak{E}_{n+1}^{\{1,3\}}`, Lyndon
algebras) of `arXiv:2201.03098`: linear spaces `(LS1)–(LS3)`, parallelisms, `thm:feebleLyndon`,
the `L_∞` distinguished-line presentation (`LyndonGeometry`, `IsResolvingParallelism`,
`linearSpace_deleted`, `deletedParallel`, `AdjoinedPoint`, `AdjoinedLine`), the near-pencil
observation (`n ≥ 3`), `(LS4)–(LS5)`, affine Lyndon geometries, `thm:qualLyndon`, affine planes
of order `≥ 3` (`ZMod 3 × ZMod 3`), and small color counts `n = 1, 2, 3`.

## Main declarations

- `Papers.arxiv_2201_03098.LinearSpace`, `Papers.arxiv_2201_03098.IsParallelism`,
  `Papers.arxiv_2201_03098.parallelismColoring`, `Papers.arxiv_2201_03098.CliqueLine`,
  `Papers.arxiv_2201_03098.isFeeblyRepresentable_lyndon_iff_linearSpace` (`thm:feebleLyndon`).
- `Papers.arxiv_2201_03098.NearPencilPoint`, `Papers.arxiv_2201_03098.NearPencilLine`,
  `Papers.arxiv_2201_03098.isFeeblyRepresentable_lyndon_of_three_le`,
  `Papers.arxiv_2201_03098.HasLS4`, `Papers.arxiv_2201_03098.HasLS5`,
  `Papers.arxiv_2201_03098.AffineLyndonGeometry`,
  `Papers.arxiv_2201_03098.isQualColoring_parallelismColoring_iff` (`thm:qualLyndon`),
  `Papers.arxiv_2201_03098.IsResolvingParallelism`,
  `Papers.arxiv_2201_03098.LinearSpaceAtInf`,
  `Papers.arxiv_2201_03098.LyndonGeometry`,
  `Papers.arxiv_2201_03098.AdjoinedPoint`, `Papers.arxiv_2201_03098.AdjoinedLine`,
  `Papers.arxiv_2201_03098.linearSpaceAtInf_adjoined`,
  `Papers.arxiv_2201_03098.lyndonGeometry_adjoined`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_lyndon_one`,
  `Papers.arxiv_2201_03098.not_isFeeblyRepresentable_lyndon_two`,
  `Papers.arxiv_2201_03098.not_isQualitativelyRepresentable_lyndon_three`.

## Source correspondence & errata

- `main.tex` L1377–1433.
- Erratum in `main.tex` L1418 (`thm:qualLyndon`, `(LS5)`): `\overline{p_2p_3} \in d_1` is an index
  typo for `\overline{p_2p_3} \in d_2`.
- Erratum in `main.tex` L1399, L1425–1431: adjoining a line at infinity yields a linear space
  (`(LS1)`, `(LS3)`) precisely when the parallelism is resolving (`IsResolvingParallelism`) and has
  at least two classes; counterexamples for non-resolving parallelisms (`NearPencilLine` and a
  punctured affine plane from `thm:drop`) are formalized in `BoundaryErrata.lean`.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v w

/-! ### Linear spaces and parallelisms -/

section LinearSpacesAndParallelisms

/-- A *linear space* `(G, L)` is a partial linear configuration satisfying `(LS1)` (every pair of
distinct points lies on a line), `(LS2)` (`Configuration.PartialLinear`), and `(LS3)` (every line
contains at least two distinct points). -/
class LinearSpace (G L : Type*) [Membership G L] : Prop extends
    Configuration.PartialLinear G L where
  /-- `(LS1)`: every pair of distinct points is contained in a line. -/
  exists_line_mem : ∀ {p₁ p₂ : G}, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l
  /-- `(LS3)`: every line contains at least two distinct points. -/
  exists_two_points_mem : ∀ l : L, ∃ p₁ p₂ : G, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l

@[simp, grind =] lemma linearSpace_iff {G L : Type*} [Membership G L] :
    LinearSpace G L ↔ Configuration.PartialLinear G L ∧
      (∀ {p₁ p₂ : G}, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ l : L, ∃ p₁ p₂ : G, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l) :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.exists_line_mem, h.exists_two_points_mem⟩,
   fun ⟨hp, h1, h3⟩ ↦ { toPartialLinear := hp, exists_line_mem := h1, exists_two_points_mem := h3 }⟩

namespace LinearSpace

variable {G L : Type*} [Membership G L] [LinearSpace G L]

/-- Every pair of distinct points in a linear space lies on a unique line. -/
theorem existsUnique_line {p₁ p₂ : G} (hne : p₁ ≠ p₂) : ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  obtain ⟨l, h₁, h₂⟩ := LinearSpace.exists_line_mem (L := L) hne
  exact ⟨l, ⟨h₁, h₂⟩, fun l' hl' ↦ Configuration.PartialLinear.eq_of_ne_point hne hl'.1 hl'.2 h₁ h₂⟩

/-- The unique joining line `\overline{p₁p₂}` of two distinct points in a linear space. -/
noncomputable def joinLine {p₁ p₂ : G} (hne : p₁ ≠ p₂) : L := (existsUnique_line hne).choose

@[simp] lemma mem_joinLine_left {p₁ p₂ : G} (hne : p₁ ≠ p₂) : p₁ ∈ joinLine (L := L) hne :=
  (existsUnique_line hne).choose_spec.1.1

@[simp] lemma mem_joinLine_right {p₁ p₂ : G} (hne : p₁ ≠ p₂) : p₂ ∈ joinLine (L := L) hne :=
  (existsUnique_line hne).choose_spec.1.2

lemma eq_joinLine_iff {p₁ p₂ : G} (hne : p₁ ≠ p₂) {l : L} : l = joinLine hne ↔ p₁ ∈ l ∧ p₂ ∈ l :=
  ⟨by rintro rfl; exact ⟨mem_joinLine_left hne, mem_joinLine_right hne⟩,
   fun h ↦ (existsUnique_line hne).choose_spec.2 l h⟩

lemma joinLine_comm {p₁ p₂ : G} (hne : p₁ ≠ p₂) :
    joinLine (L := L) hne.symm = joinLine hne :=
  (eq_joinLine_iff hne).mpr ⟨mem_joinLine_right hne.symm, mem_joinLine_left hne.symm⟩

/-- Two lines with the same point set in a linear space are equal. -/
theorem line_eq_of_set_eq {l₁ l₂ : L} (h : ∀ p : G, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  obtain ⟨p₁, p₂, hne, hp₁, hp₂⟩ := LinearSpace.exists_two_points_mem (G := G) l₁
  exact Configuration.PartialLinear.eq_of_ne_point hne hp₁ hp₂ ((h p₁).mp hp₁) ((h p₂).mp hp₂)

/-- `(LS2)`: distinct lines intersect in at most one point. -/
theorem eq_or_inter_subsingleton {l₁ l₂ : L} :
    l₁ = l₂ ∨ Set.Subsingleton {p : G | p ∈ l₁ ∧ p ∈ l₂} :=
  by_cases (fun h : l₁ = l₂ ↦ Or.inl h) fun h ↦ Or.inr fun _ hp₁ _ hp₂ ↦
    Configuration.PartialLinear.eq_of_ne_line h hp₁.1 hp₂.1 hp₁.2 hp₂.2

end LinearSpace

/-- Every combinatorial affine plane is a linear space. -/
instance instLinearSpaceOfAffinePlane (G L : Type*) [Membership G L]
    [Configuration.AffinePlane G L] : LinearSpace G L where
  exists_line_mem hne :=
    let ⟨l, hl, _⟩ := Configuration.AffinePlane.existsUnique_line hne; ⟨l, hl⟩
  exists_two_points_mem := Configuration.AffinePlane.exists_pair_mem_line

/-- A *parallelism* on `(G, L)` is an equivalence relation `r` on lines such that related lines
are `Configuration.Parallel` (either equal or disjoint). -/
structure IsParallelism (G L : Type*) [Membership G L] (r : L → L → Prop) : Prop where
  /-- `r` is an equivalence relation on `L`. -/
  equiv : Equivalence r
  /-- Related lines are `Configuration.Parallel`. -/
  parallel_of_rel : ∀ {l₁ l₂ : L}, r l₁ l₂ → Configuration.Parallel G l₁ l₂

@[simp, grind =] lemma isParallelism_iff {G L : Type*} [Membership G L] {r : L → L → Prop} :
    IsParallelism G L r ↔
      Equivalence r ∧ ∀ {l₁ l₂ : L}, r l₁ l₂ → Configuration.Parallel G l₁ l₂ :=
  ⟨fun h ↦ ⟨h.equiv, h.parallel_of_rel⟩, fun ⟨he, hp⟩ ↦ ⟨he, hp⟩⟩

lemma IsParallelism.eq_of_mem {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {l₁ l₂ : L} (h : r l₁ l₂) {p : G}
    (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) : l₁ = l₂ :=
  (hr.parallel_of_rel h).eq_of_mem hp₁ hp₂

/-- The `Setoid` on `L` determined by a parallelism `hr : IsParallelism G L r`. -/
@[expose] def parallelismSetoid {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) : Setoid L := ⟨r, hr.equiv⟩

@[simp] lemma parallelismSetoid_quotient_eq_iff {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {l₁ l₂ : L} :
    Quotient.mk (parallelismSetoid hr) l₁ = Quotient.mk (parallelismSetoid hr) l₂ ↔ r l₁ l₂ :=
  Quotient.eq

/-- The identity relation `Eq` on lines is always a parallelism (the trivial parallelism). -/
theorem isParallelism_eq (G L : Type*) [Membership G L] :
    IsParallelism G L (Eq : L → L → Prop) := ⟨eq_equivalence, fun h ↦ Or.inl h⟩

/-- Canonical bijection between parallel classes of the trivial parallelism `Eq` and `L`. -/
@[expose] def eqParallelismQuotientEquiv (G L : Type*) [Membership G L] :
    Quotient (parallelismSetoid (isParallelism_eq G L)) ≃ L where
  toFun := Quotient.lift id fun _ _ h ↦ h
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := rfl

@[simp] lemma eqParallelismQuotientEquiv_mk (G L : Type*) [Membership G L] (l : L) :
    eqParallelismQuotientEquiv G L (Quotient.mk (parallelismSetoid (isParallelism_eq G L)) l) =
      l := rfl

/-- In any `Configuration.AffinePlane`, `Configuration.Parallel G` is a parallelism. -/
theorem isParallelism_parallel (G L : Type*) [Membership G L] [Configuration.AffinePlane G L] :
    IsParallelism G L (Configuration.Parallel G) :=
  ⟨Configuration.equivalence_parallel G L, fun h ↦ h⟩

/-- Canonical bijection between parallel classes of `isParallelism_parallel` and
`Configuration.Direction G L`. -/
@[expose] def parallelismQuotientEquivDirection (G L : Type*) [Membership G L]
    [Configuration.AffinePlane G L] :
    Quotient (parallelismSetoid (isParallelism_parallel G L)) ≃ Configuration.Direction G L where
  toFun := Quotient.lift (Configuration.directionOf G) fun _ _ h ↦
    Configuration.directionOf_eq_iff.mpr h
  invFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦ Quotient.sound h
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv d := Quotient.inductionOn d fun _ ↦ rfl

end LinearSpacesAndParallelisms

/-! ### Theorem `thm:feebleLyndon`: Feeble representations and linear-space parallelisms -/

section FeebleLyndon

/-- Complete-graph edge coloring on `G` induced by a linear space `(G, L)`, a parallelism `r`,
and a bijection `e` from the parallel classes of `r` to `C`. -/
noncomputable def parallelismColoring {G L C : Type*} [Membership G L] [LinearSpace G L]
    {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) : SimpleGraph.TopEdgeLabeling G C :=
  SimpleGraph.EdgeLabeling.mk
    (fun _ _ hpq ↦ e (Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine hpq)))
    (fun _ _ hpq ↦ congrArg (fun l ↦ e (Quotient.mk (parallelismSetoid hr) l))
      (LinearSpace.joinLine_comm hpq))

@[simp] lemma parallelismColoring_get {G L C : Type*} [Membership G L] [LinearSpace G L]
    {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) {p q : G} (hpq : p ≠ q) :
    (parallelismColoring hr e).get p q hpq =
      e (Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine hpq)) := by
  unfold parallelismColoring; exact SimpleGraph.EdgeLabeling.get_mk _ _ p q hpq

/-- `parallelismColoring` is surjective whenever `G` is nonempty. -/
theorem isSurjectiveColoring_parallelismColoring {G L C : Type*} [Membership G L]
    [LinearSpace G L] [Nonempty G] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) :
    IsSurjectiveColoring (parallelismColoring hr e) := by
  rw [isSurjectiveColoring_iff]; refine ⟨inferInstance, fun a ↦ ?_⟩
  obtain ⟨l, hl⟩ := Quotient.exists_rep (e.symm a)
  obtain ⟨p₁, p₂, hp₁₂, hp₁l, hp₂l⟩ := LinearSpace.exists_two_points_mem (G := G) l
  refine ⟨p₁, p₂, hp₁₂, ?_⟩
  rw [parallelismColoring_get, ← (LinearSpace.eq_joinLine_iff hp₁₂).mpr ⟨hp₁l, hp₂l⟩, hl,
    e.apply_symm_apply]

private lemma parallelismColoring_all_eq_of_eq {G L C : Type*} [Membership G L]
    [LinearSpace G L] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) {x y z : G}
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y)
    (heq : (parallelismColoring hr e).get x z hxz = (parallelismColoring hr e).get z y hzy) :
    (parallelismColoring hr e).get x y hxy = (parallelismColoring hr e).get x z hxz := by
  simp only [parallelismColoring_get] at heq ⊢
  have hline : LinearSpace.joinLine (L := L) hxz = LinearSpace.joinLine hzy := hr.eq_of_mem
    ((parallelismSetoid_quotient_eq_iff hr).mp (e.injective heq))
    (LinearSpace.mem_joinLine_right hxz) (LinearSpace.mem_joinLine_left hzy)
  rw [← (LinearSpace.eq_joinLine_iff hxy).mpr
    ⟨LinearSpace.mem_joinLine_left hxz, hline ▸ LinearSpace.mem_joinLine_right hzy⟩]

/-- Forward direction of Theorem `thm:feebleLyndon`: a linear space with a parallelism yields a
feeble `{1, 3}`-coloring. -/
theorem isFeebleColoring_parallelismColoring {G L C : Type*} [Membership G L]
    [LinearSpace G L] [Nonempty G] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) :
    IsFeebleColoring ({1, 3} : Set ℕ) (parallelismColoring hr e) := by
  rw [isFeebleColoring_iff]
  refine ⟨isSurjectiveColoring_parallelismColoring hr e, fun x y z hxz hzy hxy ↦ ?_⟩
  set c₁ := (parallelismColoring hr e).get x z hxz
  set c₂ := (parallelismColoring hr e).get z y hzy
  set c₃ := (parallelismColoring hr e).get x y hxy
  by_cases h₁₂ : c₁ = c₂
  · rw [(ncard_triple_eq_one c₁ c₂ c₃).mpr
      ⟨h₁₂, h₁₂.symm.trans (parallelismColoring_all_eq_of_eq hr e hxz hzy hxy h₁₂).symm⟩]; simp
  by_cases h₁₃ : c₁ = c₃
  · have h₂ := parallelismColoring_all_eq_of_eq hr e hxy.symm hxz hzy.symm
      ((SimpleGraph.EdgeLabeling.get_comm x y hxy.symm).trans h₁₃.symm)
    exact False.elim (h₁₂ (h₁₃.trans ((SimpleGraph.EdgeLabeling.get_comm z y hzy.symm).symm.trans
      (h₂.trans (SimpleGraph.EdgeLabeling.get_comm x y hxy.symm))).symm))
  by_cases h₂₃ : c₂ = c₃
  · have h₁ := parallelismColoring_all_eq_of_eq hr e hzy hxy.symm hxz.symm
      (h₂₃.trans (SimpleGraph.EdgeLabeling.get_comm x y hxy.symm).symm)
    exact False.elim (h₁₂ ((SimpleGraph.EdgeLabeling.get_comm x z hxz.symm).symm.trans h₁))
  rw [(ncard_triple_eq_three c₁ c₂ c₃).mpr ⟨h₁₂, h₁₃, h₂₃⟩]; simp

/-- Algebraic forward direction of Theorem `thm:feebleLyndon`. -/
theorem isFeeblyRepresentable_of_linearSpace {G : Type v} {C : Type u} {L : Type w}
    [Membership G L] [LinearSpace G L] [Nonempty G] {r : L → L → Prop}
    (hr : IsParallelism G L r) (e : Quotient (parallelismSetoid hr) ≃ C) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C {1, 3}) :=
  isFeeblyRepresentable_of_coloring (isFeebleColoring_parallelismColoring hr e)

/-- Maximal monochromatic cliques of size `≥ 2` in a `{1, 3}`-edge coloring `c`. -/
structure CliqueLine {V : Type v} {C : Type u} (c : SimpleGraph.TopEdgeLabeling V C) :
    Type (max u v) where
  /-- Common color shared by all edges inside this maximal monochromatic clique. -/
  color : C
  /-- Vertex subset forming the line. -/
  points : Set V
  /-- Nondegeneracy and clique characterization: at least two points and maximal `color`-clique. -/
  exists_edge : ∃ (x y : V) (hxy : x ≠ y), c.get x y hxy = color ∧
    points = {z : V | z = x ∨ ∃ hxz : x ≠ z, c.get x z hxz = color}

@[ext] theorem CliqueLine.ext {V : Type v} {C : Type u} {c : SimpleGraph.TopEdgeLabeling V C}
    {l₁ l₂ : CliqueLine c} (hc : l₁.color = l₂.color) (hp : l₁.points = l₂.points) :
    l₁ = l₂ := by cases l₁; cases l₂; cases hc; cases hp; rfl

instance instMembershipCliqueLine {V : Type v} {C : Type u}
    (c : SimpleGraph.TopEdgeLabeling V C) : Membership V (CliqueLine c) := ⟨fun l p ↦ p ∈ l.points⟩

@[simp] lemma mem_cliqueLine_iff {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} {p : V} {l : CliqueLine c} :
    p ∈ l ↔ p ∈ l.points := Iff.rfl

/-- Parallelism on `CliqueLine c`: two clique lines are parallel iff they share the same color. -/
def cliqueParallel {V : Type v} {C : Type u} (c : SimpleGraph.TopEdgeLabeling V C)
    (l₁ l₂ : CliqueLine c) : Prop := l₁.color = l₂.color

@[simp] lemma cliqueParallel_iff {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} {l₁ l₂ : CliqueLine c} :
    cliqueParallel c l₁ l₂ ↔ l₁.color = l₂.color := by unfold cliqueParallel; rfl

private lemma feeble_lyndon_eq_of_eq {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c)
    {x y z : V} (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y)
    (heq : c.get x z hxz = c.get z y hzy) : c.get x y hxy = c.get x z hxz := by
  have hmem := ((isFeebleColoring_iff c).mp hc).2 x y z hxz hzy hxy
  have hle : ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ≤ 2 := by
    have hset : ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C) =
        {c.get x z hxz, c.get x y hxy} := by ext t; simp [heq]
    rw [hset]; exact (Set.ncard_insert_le _ _).trans (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have h1 : ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard = 1 := by omega
  exact ((ncard_triple_eq_one _ _ _).mp h1).2.symm.trans heq.symm

/-- Every `CliqueLine` contains at least two distinct points. -/
theorem CliqueLine.exists_two_points_mem {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (l : CliqueLine c) :
    ∃ p₁ p₂ : V, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l := by
  obtain ⟨x, y, hxy, hcol, hpts⟩ := l.exists_edge
  refine ⟨x, y, hxy, ?_, ?_⟩ <;> simp [mem_cliqueLine_iff, hpts, hxy, hcol]

/-- Every edge between distinct points of a `CliqueLine` has color `l.color`. -/
theorem CliqueLine.get_eq_color_of_mem {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c)
    {l : CliqueLine c} {p₁ p₂ : V} (hne : p₁ ≠ p₂) (hp₁ : p₁ ∈ l) (hp₂ : p₂ ∈ l) :
    c.get p₁ p₂ hne = l.color := by
  obtain ⟨x, _, _, _, hpts⟩ := l.exists_edge; rw [mem_cliqueLine_iff, hpts] at hp₁ hp₂
  rcases hp₁ with rfl | ⟨hxp₁, hcp₁⟩
  · rcases hp₂ with rfl | ⟨_, hcp₂⟩ <;> first | exact False.elim (hne rfl) | exact hcp₂
  rcases hp₂ with rfl | ⟨hxp₂, hcp₂⟩
  · rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcp₁
  have h1 : c.get p₁ x hxp₁.symm = c.get x p₂ hxp₂ := by
    rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcp₁.trans hcp₂.symm
  exact ((feeble_lyndon_eq_of_eq hc hxp₁.symm hxp₂ hne h1).trans h1).trans hcp₂

/-- Any point `p ∈ l` generates `l.points` as its `l.color`-neighborhood. -/
theorem CliqueLine.points_eq_of_mem {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c)
    {l : CliqueLine c} {p : V} (hp : p ∈ l) :
    l.points = {z : V | z = p ∨ ∃ hpz : p ≠ z, c.get p z hpz = l.color} := by
  ext z; constructor
  · intro hz; by_cases hzp : z = p; · exact Or.inl hzp
    exact Or.inr ⟨Ne.symm hzp, l.get_eq_color_of_mem hc (Ne.symm hzp) hp hz⟩
  · rintro (rfl | ⟨hpz, hcpz⟩); · exact hp
    obtain ⟨x, _, _, _, hpts⟩ := l.exists_edge; rw [hpts]
    by_cases hzx : z = x; · exact Or.inl hzx
    refine Or.inr ⟨Ne.symm hzx, ?_⟩
    by_cases hpx : p = x; · subst hpx; exact hcpz
    have hxp := l.get_eq_color_of_mem hc (Ne.symm hpx) (by simp [mem_cliqueLine_iff, hpts]) hp
    exact (feeble_lyndon_eq_of_eq hc (Ne.symm hpx) hpz (Ne.symm hzx)
      (hxp.trans hcpz.symm)).trans hxp

/-- Under a feeble `{1, 3}`-coloring, `CliqueLine c` forms a linear space. -/
theorem linearSpace_cliqueLine {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c) :
    LinearSpace V (CliqueLine c) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂; · exact Or.inl hp
    refine Or.inr (CliqueLine.ext ((l₁.get_eq_color_of_mem hc hp h₁₁ h₂₁).symm.trans
      (l₂.get_eq_color_of_mem hc hp h₁₂ h₂₂)) ?_)
    rw [l₁.points_eq_of_mem hc h₁₁, l₂.points_eq_of_mem hc h₁₂,
      ← l₁.get_eq_color_of_mem hc hp h₁₁ h₂₁, ← l₂.get_eq_color_of_mem hc hp h₁₂ h₂₂]
  exists_line_mem {p₁ p₂} hne :=
    ⟨⟨c.get p₁ p₂ hne, {z : V | z = p₁ ∨ ∃ h : p₁ ≠ z, c.get p₁ z h = c.get p₁ p₂ hne},
      ⟨p₁, p₂, hne, rfl, rfl⟩⟩, by simp [mem_cliqueLine_iff], by simp [mem_cliqueLine_iff, hne]⟩
  exists_two_points_mem l := l.exists_two_points_mem

/-- Under a feeble `{1, 3}`-coloring, `cliqueParallel c` is a parallelism on `CliqueLine c`. -/
theorem isParallelism_cliqueParallel {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c) :
    IsParallelism V (CliqueLine c) (cliqueParallel c) := by
  refine ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, fun {l₁ l₂} hcol ↦ ?_⟩
  rw [Configuration.parallel_iff]
  by_cases hinter : ∃ p : V, p ∈ l₁ ∧ p ∈ l₂
  · obtain ⟨p, hp₁, hp₂⟩ := hinter; refine Or.inl (CliqueLine.ext hcol ?_)
    rw [l₁.points_eq_of_mem hc hp₁, l₂.points_eq_of_mem hc hp₂, hcol]
  · push Not at hinter; exact Or.inr fun p ⟨hp₁, hp₂⟩ ↦ hinter p hp₁ hp₂

/-- Canonical bijection between `cliqueParallel c` blocks and `C`. -/
noncomputable def cliqueQuotientEquiv {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c) :
    Quotient (parallelismSetoid (isParallelism_cliqueParallel hc)) ≃ C where
  toFun := Quotient.lift CliqueLine.color fun _ _ h ↦ h
  invFun a :=
    let h := ((isSurjectiveColoring_iff c).mp ((isFeebleColoring_iff c).mp hc).1).2 a
    Quotient.mk _ ⟨a, {z : V | z = h.choose ∨ ∃ hxz : h.choose ≠ z, c.get h.choose z hxz = a},
      ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec, rfl⟩⟩
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound (cliqueParallel_iff.mpr rfl)
  right_inv _ := rfl

@[simp] lemma cliqueQuotientEquiv_mk {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c)
    (l : CliqueLine c) :
    cliqueQuotientEquiv hc (Quotient.mk (parallelismSetoid (isParallelism_cliqueParallel hc)) l) =
      l.color := by unfold cliqueQuotientEquiv; rfl

/-- The coloring induced by `CliqueLine c` and `cliqueQuotientEquiv hc` equals `c`. -/
theorem parallelismColoring_cliqueLine_eq {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c) :
    let _ : LinearSpace V (CliqueLine c) := linearSpace_cliqueLine hc
    parallelismColoring (isParallelism_cliqueParallel hc) (cliqueQuotientEquiv hc) = c := by
  let _ : LinearSpace V (CliqueLine c) := linearSpace_cliqueLine hc
  ext p q hpq; rw [parallelismColoring_get, cliqueQuotientEquiv_mk]
  exact ((LinearSpace.joinLine (L := CliqueLine c) hpq).get_eq_color_of_mem hc hpq
    (LinearSpace.mem_joinLine_left hpq) (LinearSpace.mem_joinLine_right hpq)).symm

/-- Converse of Theorem `thm:feebleLyndon`. -/
theorem exists_linearSpace_of_isFeebleColoring {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1, 3} : Set ℕ) c) :
    ∃ (L : Type (max u v)) (_ : Membership V L) (_ : LinearSpace V L)
      (r : L → L → Prop) (hr : IsParallelism V L r)
      (e : Quotient (parallelismSetoid hr) ≃ C), Nonempty V ∧ parallelismColoring hr e = c :=
  ⟨CliqueLine c, instMembershipCliqueLine c, linearSpace_cliqueLine hc, cliqueParallel c,
    isParallelism_cliqueParallel hc, cliqueQuotientEquiv hc,
    ((isSurjectiveColoring_iff c).mp ((isFeebleColoring_iff c).mp hc).1).1,
    parallelismColoring_cliqueLine_eq hc⟩

/-- Equivalence characterization of feeble representability of `ChromaticAlg C {1, 3}` over
an arbitrary base universe `v`. -/
theorem isFeeblyRepresentable_lyndon_iff_linearSpace {C : Type u} [Finite C] :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg C {1, 3}) ↔
      ∃ (G : Type v) (L : Type (max u v)) (_ : Membership G L) (_ : LinearSpace G L)
        (r : L → L → Prop) (hr : IsParallelism G L r),
        Nonempty G ∧ Nonempty (Quotient (parallelismSetoid hr) ≃ C) := by
  rw [isFeeblyRepresentable_iff_coloring_exists.{u, v}]; constructor
  · rintro ⟨V, c, hc⟩
    obtain ⟨L, _, _, r, hr, e, hV, _⟩ := exists_linearSpace_of_isFeebleColoring hc
    exact ⟨V, L, inferInstance, inferInstance, r, hr, hV, ⟨e⟩⟩
  · rintro ⟨G, L, _, _, r, hr, _, ⟨e⟩⟩
    exact ⟨G, parallelismColoring hr e, isFeebleColoring_parallelismColoring hr e⟩

end FeebleLyndon

/-! ### Near-pencil linear spaces and Observation `obs:3-feeble` for `S = {1, 3}` -/

section NearPencil

/-- Point type of the `n`-point near-pencil linear space (`Fin n`). -/
abbrev NearPencilPoint (n : ℕ) : Type := Fin n

/-- Line type of the `n`-point near-pencil: `base` (`{1, ..., n - 1}`) and `spoke i`
(`{0, i + 1}`). -/
inductive NearPencilLine (n : ℕ) : Type where
  | base : NearPencilLine n
  | spoke (i : Fin (n - 1)) : NearPencilLine n
  deriving DecidableEq

/-- Point-line incidence on the `n`-point near-pencil. -/
@[expose] def nearPencilMem {n : ℕ} (l : NearPencilLine n) (p : NearPencilPoint n) : Prop :=
  match l with | .base => 0 < p.val | .spoke i => p.val = 0 ∨ p.val = i.val + 1

instance instMembershipNearPencil (n : ℕ) :
    Membership (NearPencilPoint n) (NearPencilLine n) := ⟨nearPencilMem⟩

@[simp] lemma mem_nearPencilLine_base_iff {n : ℕ} {p : NearPencilPoint n} :
    p ∈ (NearPencilLine.base : NearPencilLine n) ↔ 0 < p.val := Iff.rfl

@[simp] lemma mem_nearPencilLine_spoke_iff {n : ℕ} {i : Fin (n - 1)} {p : NearPencilPoint n} :
    p ∈ (NearPencilLine.spoke i : NearPencilLine n) ↔ p.val = 0 ∨ p.val = i.val + 1 := Iff.rfl

/-- Explicit bijection between `NearPencilLine n` and `Fin n` when `1 ≤ n`. -/
@[expose] def nearPencilLineEquivFin {n : ℕ} (hn : 1 ≤ n) : NearPencilLine n ≃ Fin n where
  toFun | .base => ⟨0, hn⟩ | .spoke i => ⟨i.val + 1, by omega⟩
  invFun k := if hk : k.val = 0 then .base else .spoke ⟨k.val - 1, by omega⟩
  left_inv l := by cases l <;> simp
  right_inv k := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]; exact Fin.ext hk.symm
    · simp [hk, show k.val - 1 + 1 = k.val by omega]

@[simp] lemma nearPencilLineEquivFin_base {n : ℕ} (hn : 1 ≤ n) :
    nearPencilLineEquivFin hn .base = ⟨0, hn⟩ := rfl

@[simp] lemma nearPencilLineEquivFin_spoke {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    nearPencilLineEquivFin hn (.spoke i) = ⟨i.val + 1, by omega⟩ := rfl

/-- For `3 ≤ n`, the near-pencil `(Fin n, NearPencilLine n)` is a linear space. -/
theorem linearSpace_nearPencil {n : ℕ} (hn : 3 ≤ n) :
    LinearSpace (NearPencilPoint n) (NearPencilLine n) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂; · exact Or.inl hp
    refine Or.inr ?_; have hval : p₁.val ≠ p₂.val := fun h ↦ hp (Fin.ext h)
    cases l₁ <;> cases l₂ <;>
      simp only [mem_nearPencilLine_base_iff, mem_nearPencilLine_spoke_iff] at * <;>
      first | omega | exact congrArg NearPencilLine.spoke (Fin.ext (by omega))
  exists_line_mem {p₁ p₂} hne := by
    have hval : p₁.val ≠ p₂.val := fun h ↦ hne (Fin.ext h)
    by_cases hp₁ : p₁.val = 0
    · refine ⟨.spoke ⟨p₂.val - 1, by omega⟩, ?_, ?_⟩ <;>
        simp [hp₁, show p₂.val - 1 + 1 = p₂.val by omega]
    by_cases hp₂ : p₂.val = 0
    · refine ⟨.spoke ⟨p₁.val - 1, by omega⟩, ?_, ?_⟩ <;>
        simp [hp₂, show p₁.val - 1 + 1 = p₁.val by omega]
    refine ⟨.base, ?_, ?_⟩ <;> simp [Nat.pos_of_ne_zero hp₁, Nat.pos_of_ne_zero hp₂]
  exists_two_points_mem l := by
    cases l with
    | base => refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩ <;> simp
    | spoke i =>
      refine ⟨⟨0, by omega⟩, ⟨i.val + 1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩ <;> simp

/-- Complete-graph edge `n`-coloring (`3 ≤ n`) induced by the `n`-point near-pencil with the
trivial parallelism. -/
noncomputable def nearPencilColoring {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.TopEdgeLabeling (NearPencilPoint n) (Fin n) :=
  let _ : LinearSpace (NearPencilPoint n) (NearPencilLine n) := linearSpace_nearPencil hn
  parallelismColoring (isParallelism_eq (NearPencilPoint n) (NearPencilLine n))
    ((eqParallelismQuotientEquiv (NearPencilPoint n) (NearPencilLine n)).trans
      (nearPencilLineEquivFin (by omega)))

/-- The near-pencil edge `n`-coloring (`3 ≤ n`) is a feeble `{1, 3}`-coloring. -/
theorem isFeebleColoring_nearPencilColoring {n : ℕ} (hn : 3 ≤ n) :
    IsFeebleColoring ({1, 3} : Set ℕ) (nearPencilColoring hn) := by
  let _ := linearSpace_nearPencil hn; have _ : Nonempty (NearPencilPoint n) := ⟨⟨0, by omega⟩⟩
  exact isFeebleColoring_parallelismColoring _ _

/-- Near-pencil observation: `ChromaticAlg (Fin n) {1, 3}` is feebly representable for `n ≥ 3`.
-/
theorem isFeeblyRepresentable_lyndon_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) {1, 3}) :=
  (isFeeblyRepresentable_iff_coloring {1, 3}).mpr
    ⟨NearPencilPoint n, nearPencilColoring hn, isFeebleColoring_nearPencilColoring hn⟩

end NearPencil

/-! ### Axioms `(LS4)`, `(LS5)`, affine Lyndon geometries, and Theorem `thm:qualLyndon` -/

section QualLyndon

/-- Axiom `(LS4)`: every parallel class of `r` contains a line with at least three points. -/
def HasLS4 (G L : Type*) [Membership G L] (r : L → L → Prop) : Prop :=
  ∀ l : L, ∃ l' : L, r l l' ∧ ∃ p₁ p₂ p₃ : G,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∈ l' ∧ p₂ ∈ l' ∧ p₃ ∈ l'

lemma hasLS4_iff_quotient {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) :
    HasLS4 G L r ↔ ∀ c : Quotient (parallelismSetoid hr), ∃ l' : L,
      Quotient.mk (parallelismSetoid hr) l' = c ∧
      ∃ p₁ p₂ p₃ : G, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∈ l' ∧ p₂ ∈ l' ∧ p₃ ∈ l' := by
  unfold HasLS4; constructor
  · intro h c; obtain ⟨l, rfl⟩ := Quotient.exists_rep c; obtain ⟨l', hrel, hp⟩ := h l
    exact ⟨l', Quotient.sound (hr.equiv.symm hrel), hp⟩
  · intro h l; obtain ⟨l', hq, hp⟩ := h (Quotient.mk (parallelismSetoid hr) l)
    exact ⟨l', hr.equiv.symm ((parallelismSetoid_quotient_eq_iff hr).mp hq), hp⟩

/-- Axiom `(LS5)`: every triple of pairwise distinct parallel classes is witnessed by three
non-collinear points whose pairwise joining lines lie in the respective classes. -/
def HasLS5 (G L : Type*) [Membership G L] (r : L → L → Prop) : Prop :=
  ∀ l₁ l₂ l₃ : L, ¬ r l₁ l₂ → ¬ r l₁ l₃ → ¬ r l₂ l₃ →
    ∃ (p₁ p₂ p₃ : G) (m₁₂ m₂₃ m₃₁ : L),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ (¬ ∃ m : L, p₁ ∈ m ∧ p₂ ∈ m ∧ p₃ ∈ m) ∧
      p₁ ∈ m₁₂ ∧ p₂ ∈ m₁₂ ∧ r m₁₂ l₁ ∧ p₂ ∈ m₂₃ ∧ p₃ ∈ m₂₃ ∧ r m₂₃ l₂ ∧
      p₃ ∈ m₃₁ ∧ p₁ ∈ m₃₁ ∧ r m₃₁ l₃

lemma hasLS5_iff_quotient {G L : Type*} [Membership G L] [LinearSpace G L]
    {r : L → L → Prop} (hr : IsParallelism G L r) :
    HasLS5 G L r ↔
      ∀ c₁ c₂ c₃ : Quotient (parallelismSetoid hr), c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
        ∃ (p₁ p₂ p₃ : G) (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₃₁ : p₃ ≠ p₁),
          (¬ ∃ m : L, p₁ ∈ m ∧ p₂ ∈ m ∧ p₃ ∈ m) ∧
          Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine h₁₂) = c₁ ∧
          Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine h₂₃) = c₂ ∧
          Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine h₃₁) = c₃ := by
  unfold HasLS5; constructor
  · intro h c₁ c₂ c₃ h₁₂ h₁₃ h₂₃
    obtain ⟨l₁, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨l₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨l₃, rfl⟩ := Quotient.exists_rep c₃
    have hq (a b : L) := parallelismSetoid_quotient_eq_iff hr (l₁ := a) (l₂ := b)
    obtain ⟨p₁, p₂, p₃, m₁₂, m₂₃, m₃₁, hp₁₂, hp₁₃, hp₂₃, hnc, h1, h2, hr1, h3, h4, hr2,
      h5, h6, hr3⟩ := h l₁ l₂ l₃ (mt (hq _ _).mpr h₁₂) (mt (hq _ _).mpr h₁₃) (mt (hq _ _).mpr h₂₃)
    refine ⟨p₁, p₂, p₃, hp₁₂, hp₂₃, hp₁₃.symm, hnc, ?_, ?_, ?_⟩
    · rw [← (LinearSpace.eq_joinLine_iff hp₁₂).mpr ⟨h1, h2⟩]; exact Quotient.sound hr1
    · rw [← (LinearSpace.eq_joinLine_iff hp₂₃).mpr ⟨h3, h4⟩]; exact Quotient.sound hr2
    · rw [← (LinearSpace.eq_joinLine_iff hp₁₃.symm).mpr ⟨h5, h6⟩]; exact Quotient.sound hr3
  · intro h l₁ l₂ l₃ hr₁₂ hr₁₃ hr₂₃
    have hq (a b : L) := parallelismSetoid_quotient_eq_iff hr (l₁ := a) (l₂ := b)
    obtain ⟨p₁, p₂, p₃, h₁₂, h₂₃, h₃₁, hnc, hc₁, hc₂, hc₃⟩ := h (Quotient.mk _ l₁)
      (Quotient.mk _ l₂) (Quotient.mk _ l₃)
      (mt (hq _ _).mp hr₁₂) (mt (hq _ _).mp hr₁₃) (mt (hq _ _).mp hr₂₃)
    exact ⟨p₁, p₂, p₃, LinearSpace.joinLine h₁₂, LinearSpace.joinLine h₂₃,
      LinearSpace.joinLine h₃₁, h₁₂, h₃₁.symm, h₂₃, hnc, LinearSpace.mem_joinLine_left h₁₂,
      LinearSpace.mem_joinLine_right h₁₂, (hq _ _).mp hc₁, LinearSpace.mem_joinLine_left h₂₃,
      LinearSpace.mem_joinLine_right h₂₃, (hq _ _).mp hc₂, LinearSpace.mem_joinLine_left h₃₁,
      LinearSpace.mem_joinLine_right h₃₁, (hq _ _).mp hc₃⟩

/-- An *affine Lyndon geometry* is a linear space `(G, L)` with parallelism `r` satisfying
`(LS4)` and `(LS5)` (Section 8). -/
class AffineLyndonGeometry (G L : Type*) [Membership G L] (r : L → L → Prop) : Prop extends
    LinearSpace G L where
  isParallelism : IsParallelism G L r
  hasLS4 : HasLS4 G L r
  hasLS5 : HasLS5 G L r

/-- The *order* of an affine Lyndon geometry `(G, L, r)` is `n` when its parallelism has `n + 1`
blocks, i.e., `Nat.card (Quotient (parallelismSetoid isParallelism)) - 1`. -/
noncomputable def AffineLyndonGeometry.order (G L : Type*) [Membership G L] (r : L → L → Prop)
    [AffineLyndonGeometry G L r] : ℕ :=
  Nat.card (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism (G := G) (L := L)
    (r := r)))) - 1

lemma AffineLyndonGeometry.order_eq (G L : Type*) [Membership G L] (r : L → L → Prop)
    [AffineLyndonGeometry G L r] (hr : IsParallelism G L r) :
    AffineLyndonGeometry.order G L r = Nat.card (Quotient (parallelismSetoid hr)) - 1 := by
  unfold AffineLyndonGeometry.order; rfl

/-- When `L` is nonempty and the quotient of parallel classes is finite, the block count equals
`AffineLyndonGeometry.order G L r + 1`. -/
theorem AffineLyndonGeometry.card_blocks_eq_order_add_one (G L : Type*) [Membership G L]
    (r : L → L → Prop) [AffineLyndonGeometry G L r] [Nonempty L]
    [Finite (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism (G := G) (L := L)
      (r := r))))] :
    Nat.card (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism (G := G) (L := L)
      (r := r)))) = AffineLyndonGeometry.order G L r + 1 := by
  have hpos := @Nat.card_pos _ ⟨Quotient.mk _ (Classical.arbitrary L)⟩ ‹_›
  unfold AffineLyndonGeometry.order; omega

/-- First half of Theorem `thm:qualLyndon`: monochromatic triangles iff `HasLS4 G L r`. -/
theorem monochromatic_parallelismColoring_iff_hasLS4 {G L C : Type*} [Membership G L]
    [LinearSpace G L] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) :
    (∀ a : C, ∃ (x y z : G) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      (parallelismColoring hr e).get x z hxz = a ∧ (parallelismColoring hr e).get z y hzy = a ∧
      (parallelismColoring hr e).get x y hxy = a) ↔ HasLS4 G L r := by
  rw [hasLS4_iff_quotient hr]; constructor
  · intro h c; obtain ⟨x, y, z, hxz, hzy, hxy, h1, h2, _⟩ := h (e c)
    simp only [parallelismColoring_get] at h1 h2
    have hq1 := e.injective h1; have hq2 := e.injective h2
    have hline : LinearSpace.joinLine (L := L) hxz = LinearSpace.joinLine hzy := hr.eq_of_mem
      ((parallelismSetoid_quotient_eq_iff hr).mp (hq1.trans hq2.symm))
      (LinearSpace.mem_joinLine_right hxz) (LinearSpace.mem_joinLine_left hzy)
    exact ⟨LinearSpace.joinLine hxz, hq1, x, z, y, hxz, hxy, hzy,
      LinearSpace.mem_joinLine_left hxz, LinearSpace.mem_joinLine_right hxz,
      hline ▸ LinearSpace.mem_joinLine_right hzy⟩
  · intro h a; obtain ⟨l', hq, p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := h (e.symm a)
    refine ⟨p₁, p₂, p₃, h₁₃, h₂₃.symm, h₁₂, ?_, ?_, ?_⟩ <;> simp only [parallelismColoring_get]
    · rw [← (LinearSpace.eq_joinLine_iff h₁₃).mpr ⟨hp₁, hp₃⟩, hq, e.apply_symm_apply]
    · rw [← (LinearSpace.eq_joinLine_iff h₂₃.symm).mpr ⟨hp₃, hp₂⟩, hq, e.apply_symm_apply]
    · rw [← (LinearSpace.eq_joinLine_iff h₁₂).mpr ⟨hp₁, hp₂⟩, hq, e.apply_symm_apply]

/-- Second half of Theorem `thm:qualLyndon`: trichromatic triangles iff `HasLS5 G L r`. -/
theorem trichromatic_parallelismColoring_iff_hasLS5 {G L C : Type*} [Membership G L]
    [LinearSpace G L] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) :
    (∀ a b d : C, a ≠ b → a ≠ d → b ≠ d →
      ∃ (x y z : G) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
        (parallelismColoring hr e).get x z hxz = a ∧ (parallelismColoring hr e).get z y hzy = b ∧
        (parallelismColoring hr e).get x y hxy = d) ↔ HasLS5 G L r := by
  rw [hasLS5_iff_quotient hr]; constructor
  · intro h c₁ c₂ c₃ h₁₂ h₁₃ h₂₃
    obtain ⟨x, y, z, hxz, hzy, hxy, ha, hb, hd⟩ :=
      h (e c₁) (e c₂) (e c₃) (e.injective.ne h₁₂) (e.injective.ne h₁₃) (e.injective.ne h₂₃)
    simp only [parallelismColoring_get] at ha hb hd
    have hc₁ := e.injective ha; have hc₂ := e.injective hb
    have hc₃ : Quotient.mk (parallelismSetoid hr) (LinearSpace.joinLine hxy.symm) = c₃ := by
      rw [LinearSpace.joinLine_comm hxy]; exact e.injective hd
    have hnc : ¬ ∃ m : L, x ∈ m ∧ z ∈ m ∧ y ∈ m := fun ⟨m, hxm, hzm, hym⟩ ↦ h₁₂ <| hc₁.symm.trans <|
      (congrArg (Quotient.mk _) ((LinearSpace.eq_joinLine_iff hxz).mpr ⟨hxm, hzm⟩ |>.symm.trans
        ((LinearSpace.eq_joinLine_iff hzy).mpr ⟨hzm, hym⟩))).trans hc₂
    exact ⟨x, z, y, hxz, hzy, hxy.symm, hnc, hc₁, hc₂, hc₃⟩
  · intro h a b d hab had hbd
    obtain ⟨p₁, p₂, p₃, h₁₂, h₂₃, h₃₁, _, hc₁, hc₂, hc₃⟩ := h (e.symm a) (e.symm b) (e.symm d)
      (e.symm.injective.ne hab) (e.symm.injective.ne had) (e.symm.injective.ne hbd)
    refine ⟨p₁, p₃, p₂, h₁₂, h₂₃, h₃₁.symm, ?_, ?_, ?_⟩ <;> simp only [parallelismColoring_get]
    · rw [hc₁, e.apply_symm_apply]
    · rw [hc₂, e.apply_symm_apply]
    · rw [LinearSpace.joinLine_comm h₃₁, hc₃, e.apply_symm_apply]

/-- Combined Theorem `thm:qualLyndon`: `parallelismColoring hr e` is a qualitative
`{1, 3}`-coloring iff `(G, L, r)` satisfies `(LS4)` and `(LS5)`. -/
theorem isQualColoring_parallelismColoring_iff {G L C : Type*} [Membership G L]
    [LinearSpace G L] [Nonempty G] {r : L → L → Prop} (hr : IsParallelism G L r)
    (e : Quotient (parallelismSetoid hr) ≃ C) :
    IsQualColoring ({1, 3} : Set ℕ) (parallelismColoring hr e) ↔ HasLS4 G L r ∧ HasLS5 G L r := by
  have hfeeble := (isFeebleColoring_iff _).mp (isFeebleColoring_parallelismColoring hr e)
  rw [isQualColoring_iff]; constructor
  · intro ⟨_, htri⟩
    refine ⟨(monochromatic_parallelismColoring_iff_hasLS4 hr e).mp fun a ↦
      (htri a a a).mp (by rw [(ncard_triple_eq_one a a a).mpr ⟨rfl, rfl⟩]; simp),
      (trichromatic_parallelismColoring_iff_hasLS5 hr e).mp fun a b d hab had hbd ↦
      (htri a b d).mp (by rw [(ncard_triple_eq_three a b d).mpr ⟨hab, had, hbd⟩]; simp)⟩
  · rintro ⟨hls4, hls5⟩; refine ⟨hfeeble.1, fun a b d ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h3
      · obtain ⟨rfl, rfl⟩ := (ncard_triple_eq_one a b d).mp h1
        exact (monochromatic_parallelismColoring_iff_hasLS4 hr e).mpr hls4 a
      · obtain ⟨hab, had, hbd⟩ := (ncard_triple_eq_three a b d).mp h3
        exact (trichromatic_parallelismColoring_iff_hasLS5 hr e).mpr hls5 a b d hab had hbd
    · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩; exact hfeeble.2 x y z hxz hzy hxy

/-- Algebraic forward direction of Theorem `thm:qualLyndon`. -/
theorem isQualitativelyRepresentable_of_affineLyndonGeometry (G : Type v) (L : Type w)
    {C : Type u} [Membership G L] (r : L → L → Prop) [AffineLyndonGeometry G L r] [Nonempty G]
    (e : Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism (G := G) (L := L)
      (r := r))) ≃ C) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C {1, 3}) :=
  isQualitativelyRepresentable_of_coloring
    ((isQualColoring_parallelismColoring_iff AffineLyndonGeometry.isParallelism e).mpr
      ⟨AffineLyndonGeometry.hasLS4, AffineLyndonGeometry.hasLS5⟩)

/-- Converse of Theorem `thm:qualLyndon`. -/
theorem exists_affineLyndonGeometry_of_isQualColoring {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring ({1, 3} : Set ℕ) c) :
    ∃ (L : Type (max u v)) (_ : Membership V L) (r : L → L → Prop)
      (_ : AffineLyndonGeometry V L r)
      (e : Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism (G := V) (L := L)
        (r := r))) ≃ C),
      Nonempty V ∧ parallelismColoring AffineLyndonGeometry.isParallelism e = c := by
  have hq := (isQualColoring_iff c).mp hc; have hsurj := (isSurjectiveColoring_iff c).mp hq.1
  have hfeeble : IsFeebleColoring ({1, 3} : Set ℕ) c := (isFeebleColoring_iff c).mpr
    ⟨hq.1, fun x y z hxz hzy hxy ↦ (hq.2 _ _ _).mpr ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩⟩
  let _ : LinearSpace V (CliqueLine c) := linearSpace_cliqueLine hfeeble
  have hr := isParallelism_cliqueParallel hfeeble; let e := cliqueQuotientEquiv hfeeble
  have hcol : parallelismColoring hr e = c := parallelismColoring_cliqueLine_eq hfeeble
  have _ : Nonempty V := hsurj.1
  obtain ⟨hls4, hls5⟩ := (isQualColoring_parallelismColoring_iff hr e).mp (hcol.symm ▸ hc)
  exact ⟨CliqueLine c, instMembershipCliqueLine c, cliqueParallel c, ⟨hr, hls4, hls5⟩, e,
    hsurj.1, hcol⟩

/-- Qualitative representability of `ChromaticAlg C {1, 3}` is equivalent to the existence of
an affine Lyndon geometry on a nonempty carrier `G : Type v` with `C`-indexed parallel classes. -/
theorem isQualitativelyRepresentable_lyndon_iff_affineLyndonGeometry {C : Type u} [Finite C] :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg C {1, 3}) ↔
      ∃ (G : Type v) (L : Type (max u v)) (_ : Membership G L) (r : L → L → Prop)
        (_ : AffineLyndonGeometry G L r),
        Nonempty G ∧ Nonempty (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
          (G := G) (L := L) (r := r))) ≃ C) := by
  rw [isQualitativelyRepresentable_iff_coloring_exists.{u, v}]; constructor
  · rintro ⟨V, c, hc⟩
    obtain ⟨L, _, r, _, e, hV, _⟩ := exists_affineLyndonGeometry_of_isQualColoring hc
    exact ⟨V, L, inferInstance, r, inferInstance, hV, ⟨e⟩⟩
  · rintro ⟨G, L, _, r, _, _, ⟨e⟩⟩
    exact ⟨G, parallelismColoring AffineLyndonGeometry.isParallelism e,
      (isQualColoring_parallelismColoring_iff AffineLyndonGeometry.isParallelism e).mpr
        ⟨AffineLyndonGeometry.hasLS4, AffineLyndonGeometry.hasLS5⟩⟩

/-- Every finite-direction affine plane of order `≥ 3` is an affine Lyndon geometry under
`Configuration.Parallel G`. -/
theorem affineLyndonGeometry_of_affinePlane (G L : Type*) [Membership G L]
    [Configuration.AffinePlane G L] [Finite (Configuration.Direction G L)]
    (hord : 3 ≤ Configuration.AffinePlane.order G L) :
    AffineLyndonGeometry G L (Configuration.Parallel G) where
  toLinearSpace := instLinearSpaceOfAffinePlane G L
  isParallelism := isParallelism_parallel G L
  hasLS4 l := by
    classical
    have _ : Finite {p : G // p ∈ l} := Configuration.AffinePlane.instIsTactical.finite_pointsOn l
    cases nonempty_fintype {p : G // p ∈ l}
    have he : (3 : ℕ∞) ≤ ENat.card {p : G // p ∈ l} := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := G) (L := L) l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
      rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (show 3 ≤ Fintype.card _ by omega)
    obtain ⟨p₁⟩ := (ENat.one_le_card_iff_nonempty _).mp (le_trans (by decide : (1 : ℕ∞) ≤ 3) he)
    obtain ⟨p₂, h₂₁, -⟩ := ENat.exists_ne_ne_of_three_le he p₁ p₁
    obtain ⟨p₃, h₃₁, h₃₂⟩ := ENat.exists_ne_ne_of_three_le he p₁ p₂
    exact ⟨l, Configuration.Parallel.refl l, p₁.1, p₂.1, p₃.1, Subtype.coe_ne_coe.mpr h₂₁.symm,
      Subtype.coe_ne_coe.mpr h₃₁.symm, Subtype.coe_ne_coe.mpr h₃₂.symm, p₁.2, p₂.2, p₃.2⟩
  hasLS5 l₁ l₂ l₃ h₁₂ h₁₃ h₂₃ := by
    classical
    let p₂ := Configuration.AffinePlane.interPoint h₁₂
    have hp₂l₁ := Configuration.AffinePlane.interPoint_mem_left h₁₂
    have hp₂l₂ := Configuration.AffinePlane.interPoint_mem_right h₁₂
    obtain ⟨a, b, hab, ha, hb⟩ := Configuration.AffinePlane.exists_pair_mem_line (P := G) l₁
    obtain ⟨p₁, hp₁₂, hp₁l₁⟩ : ∃ p₁ : G, p₁ ≠ p₂ ∧ p₁ ∈ l₁ :=
      if hpa : a = p₂ then ⟨b, hpa ▸ hab.symm, hb⟩ else ⟨a, hpa, ha⟩
    let l₃' := Configuration.parallelThrough p₁ (Configuration.directionOf G l₃)
    have hr₃ : Configuration.Parallel G l₃' l₃ := Configuration.directionOf_eq_iff.mp
      (Configuration.directionOf_parallelThrough p₁ (Configuration.directionOf G l₃))
    have hp₁l₃' := Configuration.mem_parallelThrough p₁ (Configuration.directionOf G l₃)
    have h₂₃' : ¬ Configuration.Parallel G l₂ l₃' := fun h ↦ h₂₃ (h.trans hr₃)
    let p₃ := Configuration.AffinePlane.interPoint h₂₃'
    have hp₃l₂ := Configuration.AffinePlane.interPoint_mem_left h₂₃'
    have hp₃l₃' := Configuration.AffinePlane.interPoint_mem_right h₂₃'
    have hp₂₃ : p₂ ≠ p₃ := fun heq ↦ h₁₃ <|
      (Configuration.PartialLinear.eq_of_ne_point hp₁₂ hp₁l₁ hp₂l₁ hp₁l₃' (heq ▸ hp₃l₃')) ▸ hr₃
    have hp₁₃ : p₁ ≠ p₃ := fun heq ↦ hp₁₂ <| Configuration.PartialLinear.eq_of_ne_line
      (fun h ↦ h₁₂ (by rw [h])) hp₁l₁ hp₂l₁ (heq ▸ hp₃l₂) hp₂l₂
    have hnc : ¬ ∃ m : L, p₁ ∈ m ∧ p₂ ∈ m ∧ p₃ ∈ m := fun ⟨m, hm₁, hm₂, hm₃⟩ ↦ h₁₂ <|
      (Configuration.PartialLinear.eq_of_ne_point hp₁₂ hm₁ hm₂ hp₁l₁ hp₂l₁).symm.trans
        (Configuration.PartialLinear.eq_of_ne_point hp₂₃ hm₂ hm₃ hp₂l₂ hp₃l₂) ▸
          Configuration.Parallel.refl l₂
    exact ⟨p₁, p₂, p₃, l₁, l₂, l₃', hp₁₂, hp₁₃, hp₂₃, hnc, hp₁l₁, hp₂l₁,
      Configuration.Parallel.refl l₁, hp₂l₂, hp₃l₂, Configuration.Parallel.refl l₂,
      hp₃l₃', hp₁l₃', hr₃⟩

/-- Concrete non-vacuity witness: `(ZMod 3 × ZMod 3, AffinePlaneLine (ZMod 3))` is an affine
Lyndon geometry of order `3` (`4` parallel classes). -/
theorem affineLyndonGeometry_coord_zmodThree :
    AffineLyndonGeometry (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3))
      (Configuration.Parallel (ZMod 3 × ZMod 3)) :=
  affineLyndonGeometry_of_affinePlane (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3))
    (by rw [Configuration.affineOrder_coord_eq_card, Nat.card_zmod])

/-- The coordinate affine plane over `ZMod 3` has Lyndon order `3`. -/
theorem affineLyndonGeometry_order_coord_zmodThree :
    let _ := affineLyndonGeometry_coord_zmodThree
    AffineLyndonGeometry.order (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3))
      (Configuration.Parallel (ZMod 3 × ZMod 3)) = 3 := by
  intro _
  rw [AffineLyndonGeometry.order_eq _ _ _ (isParallelism_parallel _ _),
    Nat.card_congr (parallelismQuotientEquivDirection _ _)]
  exact (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)

end QualLyndon

/-! ### Small color cases `n = 1, 2, 3` for Lyndon algebras -/

section SmallLyndonCases

/-- Monochromatic coloring of `K_3` is a strong `{1, 3}`-coloring for `1` proper color. -/
theorem isStrongColoring_lyndon_finThree :
    IsStrongColoring ({1, 3} : Set ℕ) (constantColoring (Fin 3) (0 : Fin 1)) := by
  rw [isStrongColoring_iff]
  refine ⟨(isSurjectiveColoring_iff _).mpr ⟨⟨0⟩, fun a ↦ ⟨0, 1, by decide, ?_⟩⟩, ?_, ?_⟩
  · simp [Fin.eq_zero a]
  · intro x y z hxz hzy hxy; simp
  · intro a b d _ x y hxy _
    have := x.isLt; have := y.isLt; have : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    let z : Fin 3 := ⟨if x.val ≠ 0 ∧ y.val ≠ 0 then 0 else
      if x.val ≠ 1 ∧ y.val ≠ 1 then 1 else 2, by split_ifs <;> decide⟩
    refine ⟨z, fun h ↦ ?_, fun h ↦ ?_, by simp [Fin.eq_zero a], by simp [Fin.eq_zero b]⟩ <;>
      · have hv := congrArg Fin.val h; dsimp [z] at hv; split_ifs at hv <;> omega

/-- For `n = 1`, `ChromaticAlg (Fin 1) {1, 3}` is strongly representable (on `K_3`). -/
theorem isStronglyRepresentable_lyndon_one :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {1, 3}) :=
  (isStronglyRepresentable_iff_coloring {1, 3}).mpr
    ⟨Fin 3, constantColoring (Fin 3) (0 : Fin 1), isStrongColoring_lyndon_finThree⟩

/-- For `n = 1`, `ChromaticAlg (Fin 1) {1, 3}` is qualitatively representable. -/
theorem isQualitativelyRepresentable_lyndon_one :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 1) {1, 3}) := by
  have h := (RelationAlgebra.isStronglySquareRepresentable_iff).mp
    (chromaticAlg_isStronglyRepresentable_iff_square _ _ |>.mp isStronglyRepresentable_lyndon_one)
  exact (RelationAlgebra.isQualitativelyRepresentable_iff).mpr ⟨h.choose, h.choose_spec.choose,
    h.choose_spec.choose_spec.isQualRep⟩

/-- For `n = 2`, `ChromaticAlg (Fin 2) {1, 3}` is not feebly representable. -/
theorem not_isFeeblyRepresentable_lyndon_two :
    ¬ RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin 2) {1, 3}) := by
  intro h; rw [isFeeblyRepresentable_iff_coloring] at h; obtain ⟨V, c, hc⟩ := h
  have hc_iff := (isFeebleColoring_iff c).mp hc
  have hsurj := (isSurjectiveColoring_iff c).mp hc_iff.1
  have hall_eq : ∀ {x y z : V} (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      c.get x z hxz = c.get z y hzy ∧ c.get z y hzy = c.get x y hxy := fun {x y z} hxz hzy hxy ↦ by
    have hmem := hc_iff.2 x y z hxz hzy hxy
    have hle : ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set (Fin 2)).ncard ≤ 2 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans
        (by rw [Set.ncard_univ, Nat.card_fin])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact (ncard_triple_eq_one _ _ _).mp (hmem.resolve_right (by omega))
  obtain ⟨x, y, hxy, h0⟩ := hsurj.2 (0 : Fin 2)
  obtain ⟨u, v, huv, h1⟩ := hsurj.2 (1 : Fin 2)
  have heq_u : ∀ {w : V} (hwu : w ≠ u), c.get w u hwu = (1 : Fin 2) := fun {w} hwu ↦ by
    by_cases hwv : w = v; · subst hwv; rw [SimpleGraph.EdgeLabeling.get_comm]; exact h1
    exact (hall_eq hwu huv hwv).1.trans h1
  have hxy_one : c.get x y hxy = (1 : Fin 2) := by
    by_cases hxu : x = u; · subst hxu; rw [SimpleGraph.EdgeLabeling.get_comm]; exact heq_u hxy.symm
    by_cases hyu : y = u; · subst hyu; exact heq_u hxy
    exact ((hall_eq hxu (Ne.symm hyu) hxy).1.trans
      (hall_eq hxu (Ne.symm hyu) hxy).2).symm.trans (heq_u hxu)
  exact absurd (h0.symm.trans hxy_one) (by decide)

/-- For `n = 2`, `ChromaticAlg (Fin 2) {1, 3}` is not qualitatively representable. -/
theorem not_isQualitativelyRepresentable_lyndon_two :
    ¬ RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 2) {1, 3}) := fun h ↦ by
  obtain ⟨U, φ, hφ⟩ := (RelationAlgebra.isQualitativelyRepresentable_iff).mp h
  exact not_isFeeblyRepresentable_lyndon_two
    ((RelationAlgebra.isFeeblyRepresentable_iff).mpr ⟨U, φ, hφ.isFeebleRep⟩)

/-- For `n = 3`, `ChromaticAlg (Fin 3) {1, 3}` is not qualitatively representable. -/
theorem not_isQualitativelyRepresentable_lyndon_three :
    ¬ RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin 3) {1, 3}) := by
  intro h; rw [isQualitativelyRepresentable_iff_coloring] at h; obtain ⟨V, c, hc⟩ := h
  have hc_iff := (isQualColoring_iff c).mp hc
  have hsurj := (isSurjectiveColoring_iff c).mp hc_iff.1
  have htri : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set (Fin 3)).ncard ∈ ({1, 3} : Set ℕ) :=
    fun x y z hxz hzy hxy ↦ (hc_iff.2 _ _ _).mpr ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
  have hfeeble : IsFeebleColoring ({1, 3} : Set ℕ) c :=
    (isFeebleColoring_iff c).mpr ⟨hc_iff.1, htri⟩
  have h000 : ({(0 : Fin 3), 0, 0} : Set (Fin 3)).ncard ∈ ({1, 3} : Set ℕ) := by
    rw [(ncard_triple_eq_one _ _ _).mpr ⟨rfl, rfl⟩]; simp
  obtain ⟨u, v, w, huw, hwv, huv, hcuw, hcwv, hcuv⟩ := (hc_iff.2 0 0 0).mp h000
  have hx0 : ∀ x : V, (hxu : x ≠ u) → c.get x u hxu = 0 := fun x hxu ↦ by
    by_cases hxv : x = v; · subst hxv; rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcuv
    by_cases hxw : x = w; · subst hxw; rw [SimpleGraph.EdgeLabeling.get_comm]; exact hcuw
    by_contra hne0
    set a := c.get x u hxu; set b := c.get x v hxv; set d := c.get x w hxw
    have hne : ∀ {p : Fin 3} (hp : ({a, 0, p} : Set (Fin 3)).ncard ∈ ({1, 3} : Set ℕ)),
        a ≠ p ∧ 0 ≠ p := fun {p} hp ↦ ((ncard_triple_eq_three a 0 p).mp
      (hp.resolve_left fun h1 ↦ hne0 ((ncard_triple_eq_one a 0 p).mp h1).1)).2
    have h1 := htri x v u hxu huv hxv; rw [hcuv] at h1; obtain ⟨hab, h0b⟩ := hne h1
    have h2 := htri x w u hxu huw hxw; rw [hcuw] at h2; obtain ⟨had, h0d⟩ := hne h2
    have hbd : b = d := by
      have := a.isLt; have := b.isLt; have := d.isLt
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at hne0 h0b h0d hab had ⊢; omega
    have h3 := htri x v w hxw hwv hxv; rw [hcwv] at h3
    rw [(ncard_triple_eq_two d 0 b).mpr (Or.inr (Or.inl ⟨hbd.symm, h0d.symm⟩))] at h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3; omega
  have hall0 : ∀ (x y : V) (hxy : x ≠ y), c.get x y hxy = 0 := fun x y hxy ↦ by
    by_cases hxu : x = u; · subst hxu; rw [SimpleGraph.EdgeLabeling.get_comm]; exact hx0 y hxy.symm
    by_cases hyu : y = u; · subst hyu; exact hx0 x hxy
    have h1 : c.get x u hxu = c.get u y (Ne.symm hyu) := by
      rw [hx0 x hxu, SimpleGraph.EdgeLabeling.get_comm, hx0 y hyu]
    exact (feeble_lyndon_eq_of_eq hfeeble hxu (Ne.symm hyu) hxy h1).trans (hx0 x hxu)
  obtain ⟨x, y, hxy, h1⟩ := hsurj.2 (1 : Fin 3)
  exact absurd ((hall0 x y hxy).symm.trans h1) (by decide)

end SmallLyndonCases

/-! ### Line at infinity presentation (`main.tex` L1399, L1425–1431) -/

section LineAtInfinity

/-- A parallelism `r` on a linear space `(G, L)` is *resolving* when every parallel class passes
through every point of `G`: for every `p : G` and `l : L`, there is `l' : L` with `r l l'` and
`p ∈ l'`. -/
def IsResolvingParallelism (G L : Type*) [Membership G L] (r : L → L → Prop) : Prop :=
  ∀ (p : G) (l : L), ∃ l' : L, r l l' ∧ p ∈ l'

/-- Explicit characterization of `IsResolvingParallelism`. -/
lemma isResolvingParallelism_iff {G L : Type*} [Membership G L] {r : L → L → Prop} :
    IsResolvingParallelism G L r ↔ ∀ (p : G) (l : L), ∃ l' : L, r l l' ∧ p ∈ l' :=
  Iff.rfl

/-- In any affine plane, the canonical parallelism `Configuration.Parallel G` is resolving. -/
theorem isResolvingParallelism_parallel (G L : Type*) [Membership G L]
    [Configuration.AffinePlane G L] :
    IsResolvingParallelism G L (Configuration.Parallel G) := fun p l ↦
  ⟨Configuration.parallelThrough p (Configuration.directionOf G l),
    (Configuration.directionOf_eq_iff.mp
      (Configuration.directionOf_parallelThrough p (Configuration.directionOf G l))).symm,
    Configuration.mem_parallelThrough p (Configuration.directionOf G l)⟩

/-- A linear space `(P, M)` with a distinguished line `lInf : M` (the line at infinity) incident
with all other lines, where every line `l ≠ lInf` contains at least three points and at least one
point lies outside `lInf` (`main.tex` L1399). -/
structure LinearSpaceAtInf (P M : Type*) [Membership P M] where
  linearSpace : LinearSpace P M
  /-- The distinguished line at infinity `L_∞`. -/
  lInf : M
  /-- `L_∞` intersects every other line. -/
  incident_lInf : ∀ l : M, l ≠ lInf → ∃ q : P, q ∈ lInf ∧ q ∈ l
  /-- Every line other than `L_∞` contains at least three distinct points. -/
  three_points_of_ne : ∀ l : M, l ≠ lInf →
    ∃ p₁ p₂ p₃ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l
  /-- There exists at least one point off `L_∞`. -/
  exists_notMem_lInf : ∃ p : P, p ∉ lInf

private lemma exists_unique_inter_lInf {P M : Type*} [Membership P M]
    (hS : LinearSpaceAtInf P M) (l : Configuration.ResidualLine M hS.lInf) :
    ∃! q : P, q ∈ hS.lInf ∧ q ∈ l.1 := by
  let _ := hS.linearSpace
  obtain ⟨q, hqInf, hql⟩ := hS.incident_lInf l.1 l.2
  exact ⟨q, ⟨hqInf, hql⟩, fun q' ⟨hq'Inf, hq'l⟩ ↦
    Configuration.PartialLinear.eq_of_ne_line l.2 hq'l hql hq'Inf hqInf⟩

/-- Deleting `hS.lInf` from a `LinearSpaceAtInf P M` yields a linear space on
`(Configuration.ResidualPoint P hS.lInf, Configuration.ResidualLine M hS.lInf)`. -/
theorem linearSpace_deleted {P M : Type*} [Membership P M] (hS : LinearSpaceAtInf P M) :
    LinearSpace (Configuration.ResidualPoint P hS.lInf)
      (Configuration.ResidualLine M hS.lInf) := by
  let _ := hS.linearSpace
  refine
    { eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦
        (Configuration.PartialLinear.eq_or_eq (P := P) (L := M) h₁₁ h₂₁ h₁₂ h₂₂).imp
          Subtype.ext Subtype.ext
      exists_line_mem := fun {p₁ p₂} hne ↦ by
        obtain ⟨l, hl1, hl2⟩ := LinearSpace.exists_line_mem (L := M) (Subtype.coe_ne_coe.mpr hne)
        have hlInf : l ≠ hS.lInf := fun h ↦ p₁.2 (h ▸ hl1)
        exact ⟨⟨l, hlInf⟩, hl1, hl2⟩
      exists_two_points_mem := fun l ↦ by
        obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := hS.three_points_of_ne l.1 l.2
        by_cases h1 : p₁ ∈ hS.lInf
        · have h2 : p₂ ∉ hS.lInf := fun h ↦ h₁₂
            (Configuration.PartialLinear.eq_of_ne_line l.2 hp₁ hp₂ h1 h)
          have h3 : p₃ ∉ hS.lInf := fun h ↦ h₁₃
            (Configuration.PartialLinear.eq_of_ne_line l.2 hp₁ hp₃ h1 h)
          exact ⟨⟨p₂, h2⟩, ⟨p₃, h3⟩, fun h ↦ h₂₃ (Subtype.mk.inj h), hp₂, hp₃⟩
        · by_cases h2 : p₂ ∈ hS.lInf
          · have h3 : p₃ ∉ hS.lInf := fun h ↦ h₂₃
              (Configuration.PartialLinear.eq_of_ne_line l.2 hp₂ hp₃ h2 h)
            exact ⟨⟨p₁, h1⟩, ⟨p₃, h3⟩, fun h ↦ h₁₃ (Subtype.mk.inj h), hp₁, hp₃⟩
          · exact ⟨⟨p₁, h1⟩, ⟨p₂, h2⟩, fun h ↦ h₁₂ (Subtype.mk.inj h), hp₁, hp₂⟩ }

/-- Two residual lines are parallel iff they met at a common point on `hS.lInf`. -/
def deletedParallel {P M : Type*} [Membership P M] (hS : LinearSpaceAtInf P M)
    (l₁ l₂ : Configuration.ResidualLine M hS.lInf) : Prop :=
  ∃ q : P, q ∈ hS.lInf ∧ q ∈ l₁.1 ∧ q ∈ l₂.1

/-- `deletedParallel hS` is a parallelism on `(Configuration.ResidualPoint P hS.lInf,
Configuration.ResidualLine M hS.lInf)`. -/
theorem isParallelism_deletedParallel {P M : Type*} [Membership P M] (hS : LinearSpaceAtInf P M) :
    IsParallelism (Configuration.ResidualPoint P hS.lInf)
      (Configuration.ResidualLine M hS.lInf) (deletedParallel hS) := by
  let _ := hS.linearSpace
  refine ⟨⟨fun l ↦ ?_, fun {l₁ l₂} ⟨q, hqInf, h1, h2⟩ ↦ ⟨q, hqInf, h2, h1⟩,
    fun {l₁ l₂ l₃} ⟨q₁, hq₁Inf, h₁₁, h₁₂⟩ ⟨q₂, hq₂Inf, h₂₂, h₂₃⟩ ↦ ?_⟩,
    fun {l₁ l₂} ⟨q, hqInf, hq1, hq2⟩ ↦ ?_⟩
  · obtain ⟨q, hqInf, hql⟩ := hS.incident_lInf l.1 l.2
    exact ⟨q, hqInf, hql, hql⟩
  · have hqeq : q₁ = q₂ :=
      Configuration.PartialLinear.eq_of_ne_line l₂.2 h₁₂ h₂₂ hq₁Inf hq₂Inf
    exact ⟨q₁, hq₁Inf, h₁₁, hqeq ▸ h₂₃⟩
  · rw [Configuration.parallel_iff]
    by_cases heq : l₁ = l₂
    · exact Or.inl heq
    · refine Or.inr fun p ⟨hp1, hp2⟩ ↦ heq (Subtype.ext ?_)
      have hpq : p.1 ≠ q := fun h ↦ p.2 (h ▸ hqInf)
      exact Configuration.PartialLinear.eq_of_ne_point hpq hp1 hq1 hp2 hq2

/-- The parallelism obtained by deleting `hS.lInf` is always resolving. -/
theorem isResolvingParallelism_deletedParallel {P M : Type*} [Membership P M]
    (hS : LinearSpaceAtInf P M) :
    IsResolvingParallelism (Configuration.ResidualPoint P hS.lInf)
      (Configuration.ResidualLine M hS.lInf) (deletedParallel hS) := by
  let _ := hS.linearSpace
  intro p l
  obtain ⟨q, hqInf, hql⟩ := hS.incident_lInf l.1 l.2
  have hpq : p.1 ≠ q := fun h ↦ p.2 (h ▸ hqInf)
  obtain ⟨l', hpl', hql'⟩ := LinearSpace.exists_line_mem (L := M) hpq
  have hl'Inf : l' ≠ hS.lInf := fun h ↦ p.2 (h ▸ hpl')
  exact ⟨⟨l', hl'Inf⟩, ⟨q, hqInf, hql, hql'⟩, hpl'⟩

/-- Canonical bijection between parallel classes of `deletedParallel hS` and the points on
`hS.lInf` (`main.tex` L1399). -/
noncomputable def deletedQuotientEquiv {P M : Type*} [Membership P M]
    (hS : LinearSpaceAtInf P M) :
    Quotient (parallelismSetoid (isParallelism_deletedParallel hS)) ≃ {q : P // q ∈ hS.lInf} where
  toFun := Quotient.lift
    (fun l ↦ ⟨(exists_unique_inter_lInf hS l).choose,
      (exists_unique_inter_lInf hS l).choose_spec.1.1⟩)
    (fun l₁ l₂ ⟨q, hqInf, hq1, hq2⟩ ↦ Subtype.ext <| by
      have hu1 := (exists_unique_inter_lInf hS l₁).choose_spec.2 q ⟨hqInf, hq1⟩
      have hu2 := (exists_unique_inter_lInf hS l₂).choose_spec.2 q ⟨hqInf, hq2⟩
      exact hu1.symm.trans hu2)
  invFun q :=
    let _ := hS.linearSpace
    let p₀ := hS.exists_notMem_lInf.choose
    have hp₀ : p₀ ∉ hS.lInf := hS.exists_notMem_lInf.choose_spec
    have hne : p₀ ≠ q.1 := fun h ↦ hp₀ (h ▸ q.2)
    let l := LinearSpace.joinLine (L := M) hne
    have hlInf : l ≠ hS.lInf := fun h ↦ hp₀ (h ▸ LinearSpace.mem_joinLine_left hne)
    Quotient.mk _ ⟨l, hlInf⟩
  left_inv x := Quotient.inductionOn x fun l ↦ by
    let _ := hS.linearSpace
    let p₀ := hS.exists_notMem_lInf.choose
    have hp₀ : p₀ ∉ hS.lInf := hS.exists_notMem_lInf.choose_spec
    let q := (exists_unique_inter_lInf hS l).choose
    have hqInf : q ∈ hS.lInf := (exists_unique_inter_lInf hS l).choose_spec.1.1
    have hql : q ∈ l.1 := (exists_unique_inter_lInf hS l).choose_spec.1.2
    have hne : p₀ ≠ q := fun h ↦ hp₀ (h ▸ hqInf)
    apply Quotient.sound
    exact ⟨q, hqInf, LinearSpace.mem_joinLine_right hne, hql⟩
  right_inv q := Subtype.ext <| by
    let _ := hS.linearSpace
    let p₀ := hS.exists_notMem_lInf.choose
    have hp₀ : p₀ ∉ hS.lInf := hS.exists_notMem_lInf.choose_spec
    have hne : p₀ ≠ q.1 := fun h ↦ hp₀ (h ▸ q.2)
    let l := LinearSpace.joinLine (L := M) hne
    have hlInf : l ≠ hS.lInf := fun h ↦ hp₀ (h ▸ LinearSpace.mem_joinLine_left hne)
    exact ((exists_unique_inter_lInf hS ⟨l, hlInf⟩).choose_spec.2 q.1
      ⟨q.2, LinearSpace.mem_joinLine_right hne⟩).symm

/-- Points of the projective completion obtained by adjoining parallel classes of `r` as points at
infinity (`main.tex` L1399, L1425–1431). -/
inductive AdjoinedPoint (G L : Type*) [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) : Type _ where
  /-- Original affine point. -/
  | affine (p : G) : AdjoinedPoint G L hr
  /-- Point at infinity corresponding to a parallel class of `r`. -/
  | inf (c : Quotient (parallelismSetoid hr)) : AdjoinedPoint G L hr

/-- Lines of the projective completion obtained by adjoining the distinguished line at infinity
`lInf` (`main.tex` L1399, L1425–1431). -/
inductive AdjoinedLine (G L : Type*) [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) : Type _ where
  /-- Projective extension of an affine line, containing its parallel class at infinity. -/
  | line (l : L) : AdjoinedLine G L hr
  /-- The distinguished line at infinity `L_∞`. -/
  | lInf : AdjoinedLine G L hr

/-- Point-line incidence on `(AdjoinedPoint G L hr, AdjoinedLine G L hr)`. -/
def adjoinedMem {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) (m : AdjoinedLine G L hr) (p : AdjoinedPoint G L hr) : Prop :=
  match m, p with
  | .line l, .affine x => x ∈ l
  | .line l, .inf c => Quotient.mk (parallelismSetoid hr) l = c
  | .lInf, .affine _ => False
  | .lInf, .inf _ => True

instance instMembershipAdjoined (G L : Type*) [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) :
    Membership (AdjoinedPoint G L hr) (AdjoinedLine G L hr) := ⟨adjoinedMem hr⟩

@[simp] lemma mem_adjoinedLine_line_affine {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {x : G} {l : L} :
    (AdjoinedPoint.affine x : AdjoinedPoint G L hr) ∈
      (AdjoinedLine.line l : AdjoinedLine G L hr) ↔ x ∈ l := Iff.rfl

@[simp] lemma mem_adjoinedLine_line_inf {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {c : Quotient (parallelismSetoid hr)} {l : L} :
    (AdjoinedPoint.inf c : AdjoinedPoint G L hr) ∈
      (AdjoinedLine.line l : AdjoinedLine G L hr) ↔
      Quotient.mk (parallelismSetoid hr) l = c :=
  Iff.rfl

@[simp] lemma mem_adjoinedLine_lInf_affine {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {x : G} :
    (AdjoinedPoint.affine x : AdjoinedPoint G L hr) ∈
      (AdjoinedLine.lInf : AdjoinedLine G L hr) ↔ False := Iff.rfl

@[simp] lemma mem_adjoinedLine_lInf_inf {G L : Type*} [Membership G L] {r : L → L → Prop}
    (hr : IsParallelism G L r) {c : Quotient (parallelismSetoid hr)} :
    (AdjoinedPoint.inf c : AdjoinedPoint G L hr) ∈
      (AdjoinedLine.lInf : AdjoinedLine G L hr) ↔ True := Iff.rfl

/-- `(LS2)` always holds on `(AdjoinedPoint G L hr, AdjoinedLine G L hr)`. -/
theorem partialLinear_adjoined {G L : Type*} [Membership G L] [LinearSpace G L]
    {r : L → L → Prop} (hr : IsParallelism G L r) :
    Configuration.PartialLinear (AdjoinedPoint G L hr) (AdjoinedLine G L hr) where
  eq_or_eq {p₁ p₂ m₁ m₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    refine Or.inr ?_
    rcases m₁ with l₁ | _ <;> rcases m₂ with l₂ | _
    · rcases p₁ with x₁ | c₁ <;> rcases p₂ with x₂ | c₂
      · simp only [mem_adjoinedLine_line_affine] at h₁₁ h₂₁ h₁₂ h₂₂
        exact congrArg AdjoinedLine.line (Configuration.PartialLinear.eq_of_ne_point
          (fun h ↦ hp (congrArg AdjoinedPoint.affine h)) h₁₁ h₂₁ h₁₂ h₂₂)
      · simp only [mem_adjoinedLine_line_affine, mem_adjoinedLine_line_inf] at h₁₁ h₂₁ h₁₂ h₂₂
        have hr12 : r l₁ l₂ := (parallelismSetoid_quotient_eq_iff hr).mp (h₂₁.trans h₂₂.symm)
        exact congrArg AdjoinedLine.line (hr.eq_of_mem hr12 h₁₁ h₁₂)
      · simp only [mem_adjoinedLine_line_affine, mem_adjoinedLine_line_inf] at h₁₁ h₂₁ h₁₂ h₂₂
        have hr12 : r l₁ l₂ := (parallelismSetoid_quotient_eq_iff hr).mp (h₁₁.trans h₁₂.symm)
        exact congrArg AdjoinedLine.line (hr.eq_of_mem hr12 h₂₁ h₂₂)
      · simp only [mem_adjoinedLine_line_inf] at h₁₁ h₂₁
        exact absurd (congrArg AdjoinedPoint.inf (h₁₁.symm.trans h₂₁)) hp
    · rcases p₁ with x₁ | c₁ <;> rcases p₂ with x₂ | c₂
      · rw [mem_adjoinedLine_lInf_affine] at h₁₂; exact False.elim h₁₂
      · rw [mem_adjoinedLine_lInf_affine] at h₁₂; exact False.elim h₁₂
      · rw [mem_adjoinedLine_lInf_affine] at h₂₂; exact False.elim h₂₂
      · simp only [mem_adjoinedLine_line_inf] at h₁₁ h₂₁
        exact absurd (congrArg AdjoinedPoint.inf (h₁₁.symm.trans h₂₁)) hp
    · rcases p₁ with x₁ | c₁ <;> rcases p₂ with x₂ | c₂
      · rw [mem_adjoinedLine_lInf_affine] at h₁₁; exact False.elim h₁₁
      · rw [mem_adjoinedLine_lInf_affine] at h₁₁; exact False.elim h₁₁
      · rw [mem_adjoinedLine_lInf_affine] at h₂₁; exact False.elim h₂₁
      · simp only [mem_adjoinedLine_line_inf] at h₁₂ h₂₂
        exact absurd (congrArg AdjoinedPoint.inf (h₁₂.symm.trans h₂₂)) hp
    · rfl

/-- Exact sharp criterion (`main.tex` L1399 erratum): adjoining parallel classes and `L_∞` yields
a linear space iff `r` is resolving (`IsResolvingParallelism`) and has at least two blocks. -/
theorem linearSpace_adjoined_iff {G L : Type*} [Membership G L] [LinearSpace G L]
    {r : L → L → Prop} (hr : IsParallelism G L r) :
    LinearSpace (AdjoinedPoint G L hr) (AdjoinedLine G L hr) ↔
      IsResolvingParallelism G L r ∧ Nontrivial (Quotient (parallelismSetoid hr)) := by
  constructor
  · intro hLS
    let _ := hLS
    refine ⟨fun x l ↦ ?_, ?_⟩
    · have hne : (AdjoinedPoint.affine x : AdjoinedPoint G L hr) ≠
          AdjoinedPoint.inf (Quotient.mk (parallelismSetoid hr) l) := by simp
      obtain ⟨m, hm1, hm2⟩ := LinearSpace.exists_line_mem (L := AdjoinedLine G L hr) hne
      cases m with
      | lInf => rw [mem_adjoinedLine_lInf_affine] at hm1; exact False.elim hm1
      | line l' =>
        rw [mem_adjoinedLine_line_affine] at hm1
        rw [mem_adjoinedLine_line_inf] at hm2
        exact ⟨l', (parallelismSetoid_quotient_eq_iff hr).mp hm2.symm, hm1⟩
    · obtain ⟨p₁, p₂, hp12, hp1, hp2⟩ :=
        LinearSpace.exists_two_points_mem (G := AdjoinedPoint G L hr)
          (AdjoinedLine.lInf : AdjoinedLine G L hr)
      rcases p₁ with _ | c₁
      · rw [mem_adjoinedLine_lInf_affine] at hp1; exact False.elim hp1
      · rcases p₂ with _ | c₂
        · rw [mem_adjoinedLine_lInf_affine] at hp2; exact False.elim hp2
        · exact ⟨⟨c₁, c₂, fun h ↦ hp12 (congrArg AdjoinedPoint.inf h)⟩⟩
  · rintro ⟨hres, ⟨⟨c₁, c₂, hc12⟩⟩⟩
    refine
      { toPartialLinear := partialLinear_adjoined hr
        exists_line_mem := fun {p₁ p₂} hne ↦ by
          rcases p₁ with x₁ | c₁' <;> rcases p₂ with x₂ | c₂'
          · obtain ⟨l, hl1, hl2⟩ := LinearSpace.exists_line_mem (L := L)
              (fun h ↦ hne (congrArg AdjoinedPoint.affine h))
            exact ⟨.line l, (mem_adjoinedLine_line_affine hr).mpr hl1,
              (mem_adjoinedLine_line_affine hr).mpr hl2⟩
          · obtain ⟨l, rfl⟩ := Quotient.exists_rep c₂'
            obtain ⟨l', hll', hxl'⟩ := hres x₁ l
            exact ⟨.line l', (mem_adjoinedLine_line_affine hr).mpr hxl',
              (mem_adjoinedLine_line_inf hr).mpr (Quotient.sound (hr.equiv.symm hll'))⟩
          · obtain ⟨l, rfl⟩ := Quotient.exists_rep c₁'
            obtain ⟨l', hll', hxl'⟩ := hres x₂ l
            exact ⟨.line l',
              (mem_adjoinedLine_line_inf hr).mpr (Quotient.sound (hr.equiv.symm hll')),
              (mem_adjoinedLine_line_affine hr).mpr hxl'⟩
          · exact ⟨.lInf, (mem_adjoinedLine_lInf_inf hr).mpr trivial,
              (mem_adjoinedLine_lInf_inf hr).mpr trivial⟩
        exists_two_points_mem := fun m ↦ by
          cases m with
          | line l =>
            obtain ⟨p₁, p₂, hp12, hp1, hp2⟩ := LinearSpace.exists_two_points_mem (G := G) l
            exact ⟨.affine p₁, .affine p₂, fun h ↦ hp12 (AdjoinedPoint.affine.inj h),
              (mem_adjoinedLine_line_affine hr).mpr hp1, (mem_adjoinedLine_line_affine hr).mpr hp2⟩
          | lInf =>
            exact ⟨.inf c₁, .inf c₂, fun h ↦ hc12 (AdjoinedPoint.inf.inj h),
              (mem_adjoinedLine_lInf_inf hr).mpr trivial,
              (mem_adjoinedLine_lInf_inf hr).mpr trivial⟩ }

/-- Sharp converse of `main.tex` L1399: a linear space `(G, L)` with a resolving parallelism of at
least two blocks produces a `LinearSpaceAtInf` on `(AdjoinedPoint G L hr, AdjoinedLine G L hr)`. -/
noncomputable def linearSpaceAtInf_adjoined {G L : Type*} [Membership G L] [LinearSpace G L]
    [Nonempty G] {r : L → L → Prop} (hr : IsParallelism G L r)
    (hres : IsResolvingParallelism G L r)
    (hnontriv : Nontrivial (Quotient (parallelismSetoid hr))) :
    LinearSpaceAtInf (AdjoinedPoint G L hr) (AdjoinedLine G L hr) where
  linearSpace := (linearSpace_adjoined_iff hr).mpr ⟨hres, hnontriv⟩
  lInf := .lInf
  incident_lInf m hm := by
    cases m with
    | lInf => exact absurd rfl hm
    | line l => exact ⟨.inf (Quotient.mk (parallelismSetoid hr) l), by simp, by simp⟩
  three_points_of_ne m hm := by
    cases m with
    | lInf => exact absurd rfl hm
    | line l =>
      obtain ⟨p₁, p₂, hp12, hp1, hp2⟩ := LinearSpace.exists_two_points_mem (G := G) l
      exact ⟨.affine p₁, .affine p₂, .inf (Quotient.mk (parallelismSetoid hr) l),
        fun h ↦ hp12 (AdjoinedPoint.affine.inj h), by simp, by simp,
        (mem_adjoinedLine_line_affine hr).mpr hp1, (mem_adjoinedLine_line_affine hr).mpr hp2,
        (mem_adjoinedLine_line_inf hr).mpr rfl⟩
  exists_notMem_lInf := let ⟨x⟩ := ‹Nonempty G›; ⟨.affine x, by simp⟩

/-- A *Lyndon geometry* (`main.tex` L1425–1431) is a linear space `(P, M)` with a distinguished
line at infinity `lInf` whose residual affine geometry is an `AffineLyndonGeometry`. -/
structure LyndonGeometry (P M : Type*) [Membership P M] where
  /-- Underlying linear space with a distinguished line at infinity `lInf`. -/
  atInf : LinearSpaceAtInf P M
  /-- Residual geometry obtained by deleting `lInf` satisfies `(LS4)`. -/
  hasLS4 : HasLS4 (Configuration.ResidualPoint P atInf.lInf)
    (Configuration.ResidualLine M atInf.lInf) (deletedParallel atInf)
  /-- Residual geometry obtained by deleting `lInf` satisfies `(LS5)`. -/
  hasLS5 : HasLS5 (Configuration.ResidualPoint P atInf.lInf)
    (Configuration.ResidualLine M atInf.lInf) (deletedParallel atInf)

/-- Deleting `lInf` from a `LyndonGeometry` gives an `AffineLyndonGeometry` with resolving
parallelism. -/
theorem affineLyndonGeometry_deleted {P M : Type*} [Membership P M] (hL : LyndonGeometry P M) :
    AffineLyndonGeometry (Configuration.ResidualPoint P hL.atInf.lInf)
      (Configuration.ResidualLine M hL.atInf.lInf) (deletedParallel hL.atInf) where
  toLinearSpace := linearSpace_deleted hL.atInf
  isParallelism := isParallelism_deletedParallel hL.atInf
  hasLS4 := hL.hasLS4
  hasLS5 := hL.hasLS5

/-- Sharp construction of a `LyndonGeometry` from an `AffineLyndonGeometry` satisfying
`IsResolvingParallelism` and having at least two parallel classes. -/
noncomputable def lyndonGeometry_adjoined {G L : Type*} [Membership G L] (r : L → L → Prop)
    [hA : AffineLyndonGeometry G L r] [Nonempty G] (hres : IsResolvingParallelism G L r)
    (hnontriv : Nontrivial (Quotient (parallelismSetoid hA.isParallelism))) :
    LyndonGeometry (AdjoinedPoint G L hA.isParallelism) (AdjoinedLine G L hA.isParallelism) :=
  let hr := hA.isParallelism
  let hS := linearSpaceAtInf_adjoined hr hres hnontriv
  have hS_lInf : hS.lInf = .lInf := rfl
  { atInf := hS
    hasLS4 := fun l ↦ by
      cases l with | mk l₀ hl₀ => cases l₀ with
      | lInf => exact False.elim (hl₀ hS_lInf)
      | line l₀ =>
        obtain ⟨l', hl', p₁, p₂, p₃, h12, h13, h23, hp1, hp2, hp3⟩ := hA.hasLS4 l₀
        refine ⟨⟨.line l', by simp [hS_lInf]⟩,
          ⟨.inf (Quotient.mk (parallelismSetoid hr) l₀), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm hl'))⟩,
          ⟨.affine p₁, by simp [hS_lInf]⟩, ⟨.affine p₂, by simp [hS_lInf]⟩,
          ⟨.affine p₃, by simp [hS_lInf]⟩,
          fun h ↦ h12 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          fun h ↦ h13 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          fun h ↦ h23 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          (mem_adjoinedLine_line_affine hr).mpr hp1,
          (mem_adjoinedLine_line_affine hr).mpr hp2,
          (mem_adjoinedLine_line_affine hr).mpr hp3⟩
    hasLS5 := fun l₁ l₂ l₃ h12 h13 h23 ↦ by
      cases l₁ with | mk l₁ hl1 => cases l₁ with
      | lInf => exact False.elim (hl1 hS_lInf)
      | line l₁ => cases l₂ with | mk l₂ hl2 => cases l₂ with
      | lInf => exact False.elim (hl2 hS_lInf)
      | line l₂ => cases l₃ with | mk l₃ hl3 => cases l₃ with
      | lInf => exact False.elim (hl3 hS_lInf)
      | line l₃ =>
        have nr12 : ¬ r l₁ l₂ := fun h ↦ h12
          ⟨.inf (Quotient.mk (parallelismSetoid hr) l₁), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm h))⟩
        have nr13 : ¬ r l₁ l₃ := fun h ↦ h13
          ⟨.inf (Quotient.mk (parallelismSetoid hr) l₁), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm h))⟩
        have nr23 : ¬ r l₂ l₃ := fun h ↦ h23
          ⟨.inf (Quotient.mk (parallelismSetoid hr) l₂), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm h))⟩
        obtain ⟨p₁, p₂, p₃, m₁₂, m₂₃, m₃₁, hp12, hp13, hp23, hnc,
          h1, h2, hr1, h3, h4, hr2, h5, h6, hr3⟩ := hA.hasLS5 l₁ l₂ l₃ nr12 nr13 nr23
        refine ⟨⟨.affine p₁, by simp [hS_lInf]⟩, ⟨.affine p₂, by simp [hS_lInf]⟩,
          ⟨.affine p₃, by simp [hS_lInf]⟩, ⟨.line m₁₂, by simp [hS_lInf]⟩,
          ⟨.line m₂₃, by simp [hS_lInf]⟩, ⟨.line m₃₁, by simp [hS_lInf]⟩,
          fun h ↦ hp12 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          fun h ↦ hp13 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          fun h ↦ hp23 (AdjoinedPoint.affine.inj (Subtype.mk.inj h)),
          ?_,
          (mem_adjoinedLine_line_affine hr).mpr h1, (mem_adjoinedLine_line_affine hr).mpr h2,
          ⟨.inf (Quotient.mk (parallelismSetoid hr) m₁₂), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm hr1))⟩,
          (mem_adjoinedLine_line_affine hr).mpr h3, (mem_adjoinedLine_line_affine hr).mpr h4,
          ⟨.inf (Quotient.mk (parallelismSetoid hr) m₂₃), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm hr2))⟩,
          (mem_adjoinedLine_line_affine hr).mpr h5, (mem_adjoinedLine_line_affine hr).mpr h6,
          ⟨.inf (Quotient.mk (parallelismSetoid hr) m₃₁), by simp [hS_lInf], by simp,
            (mem_adjoinedLine_line_inf hr).mpr
              (Quotient.sound (s := parallelismSetoid hr) (hr.equiv.symm hr3))⟩⟩
        rintro ⟨⟨m, hm⟩, hm1, hm2, hm3⟩
        cases m with
        | line m => exact hnc ⟨m, hm1, hm2, hm3⟩
        | lInf => exact False.elim (hm hS_lInf) }

end LineAtInfinity

end

end Papers.arxiv_2201_03098
