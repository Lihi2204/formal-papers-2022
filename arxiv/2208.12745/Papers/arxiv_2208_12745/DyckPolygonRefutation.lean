module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Advances in
   the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field",
   arXiv:2208.12745 (v1), https://arxiv.org/abs/2208.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.FreeGroup.Basic
public import PaperLib.Combinatorics.Configuration.LeftAffinePlane
public import Papers.arxiv_2208_12745.Defs
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases

/-!
# Section 4: Dyck Polygons and Formal Refutation of Free-Group Claims (`arXiv:2208.12745v1`)

Formalizes the sound definitions, geometric triangle examples, and vertex graph connectivity of
Section 4 of Zaka and Peters (`arXiv:2208.12745v1`, `Paper.1.Ratio.22.August.2022.tex`,
L1156–1317), together with standard Lean axioms disproofs of the inconsistent Section 4 claims
(Definition 5 at L1190, Theorem 20 at L1202, Definition 6 at L1216, Lemma 3 at L1245, Lemma 4 at
L1260, Notation 3 at L1270, and Lemma 5 at L1283) and a joint non-vacuity witness for all standing
Section 4 hypotheses. Strictly dependent broken claims (Lemma 2 at L1237, Theorem 21 at L1293,
and Theorem 22 at L1301) are omitted.

## Main declarations

- Sound constructions: `Papers.arxiv_2208_12745.DyckPolygon`,
  `Papers.arxiv_2208_12745.dyckPolygon_three_le`,
  `Papers.arxiv_2208_12745.CombinatorialDyckPolygon`,
  `Papers.arxiv_2208_12745.DyckPolygon.toCombinatorial`,
  `Papers.arxiv_2208_12745.polygonVertexGraph`,
  `Papers.arxiv_2208_12745.dyckPolygon_vertex_reachable`,
  `Papers.arxiv_2208_12745.combinatorialDyckPolygon_vertex_reachable`,
  `Papers.arxiv_2208_12745.ex3Triangles`,
  `Papers.arxiv_2208_12745.ex3Triangles_collinear_and_offLine`.
- Standard Lean axioms disproofs:
  `Papers.arxiv_2208_12745.freeAddGroup_infinite_and_not_finite`,
  `Papers.arxiv_2208_12745.freeGroup_infinite_and_nonabelian`,
  `Papers.arxiv_2208_12745.dyckQuad`,
  `Papers.arxiv_2208_12745.dyckQuad_has_three_collinear_points`,
  `Papers.arxiv_2208_12745.dyckQuad_vertex_not_linear_comb_of_collinear`,
  `Papers.arxiv_2208_12745.dyckSum_collinear_integer_coeff_false`,
  `Papers.arxiv_2208_12745.dyck_add_neg_eq_self_collapse`,
  `Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_self_collapse`,
  `Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_one_trivial`,
  `Papers.arxiv_2208_12745.dyck_laws_contradict_polygon_nontrivial`,
  `Papers.arxiv_2208_12745.combinatorialDyck_laws_contradict_polygon_nontrivial`,
  `Papers.arxiv_2208_12745.freeMagma_not_associative`.
- Non-vacuity witness: `Papers.arxiv_2208_12745.dyckPolygon_standing_hypotheses_inhabited`.

## Source correspondence

- `Paper.1.Ratio.22.August.2022.tex` Section 4 (L1156–1317).

## Formalization Notes

Refuted Section 4 claims (formalized under standard Lean axioms):
1. Definition 5 (L1190) characterizes a free group on nonempty basis `β` as a finite set of `n`
   elements with `k mod n` linear combinations, whereas `FreeAddGroup β` and `FreeGroup β` are
   infinite for every nonempty `β` and non-abelian for `|β| ≥ 2`.
2. Theorem 20 (L1202) asserts every vertex of a Dyck polygon containing collinear ratio points is a
   `ℤ`-linear combination of those collinear ratio points; `dyckQuad` is a genuine simple polygon
   in `(ℝ × ℝ, AffinePlaneLine ℝ)` containing three collinear points `(1, 0)`, `(2, 0)`, `(3, 0)`
   on `ℓ^{OI}` and an off-line vertex `(0, 1)` outside the `ℤ`-span and `ℝ`-span of `ℓ^{OI}`.
3. Definition 6 (L1216), Lemma 4 (L1260), Notation 3 (L1270), and Lemma 5 (L1283) simultaneously
   assert `v + (-v) = v`, `0 • v = v` as identity, and `0 • g = 1 • g`, which collapse any group
   (or unital inverse algebra) to a singleton, contradicting `3 ≤ numVertices`.
4. Lemma 3 (L1245) claims a free groupoid (`FreeMagma β`) is an associative free semigroup, which
   fails for every nonempty `β`.
5. Example 3 (L1171) misprints cycle `cyc E₃` as `C → O → B₁ → B` instead of closing at `C` as
   depicted in Fig. `3cycles.png`.
6. Strictly dependent broken claims Lemma 2 (L1237), Theorem 21 (L1293), and Theorem 22 (L1301)
   are omitted.
-/

public section

namespace Papers.arxiv_2208_12745

open Configuration

section SoundDyckConstructions

/-- Definition 4 (L1161): a Dyck polygon over an ordered ring `R` in the coordinate plane
`R × R` is a canonical non-self-intersecting simple polygon `TauCeti.SimplePolygon R (R × R)`.
Whenever `[DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]`, `(R × R, LeftAffineLine R)`
is a combinatorial Desarguesian affine plane (`Configuration.isDesarguesian_leftAffine R`),
covering every ordered Desarguesian coordinate plane (both skew fields and commutative fields such
as `ℝ` via `AffinePlaneLine ℝ ≃ LeftAffineLine ℝ`). -/
abbrev DyckPolygon (R : Type*) [Ring R] [PartialOrder R] [ZeroLEOneClass R] : Type _ :=
  TauCeti.SimplePolygon R (R × R)

/-- Every `DyckPolygon R` over a linearly ordered division ring `R` has at least `3` vertices. -/
theorem dyckPolygon_three_le {R : Type*} [DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : DyckPolygon R) : 3 ≤ P.numVertices := by
  have htwo_pos : (0 : R) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  have hhalf_pos : (0 : R) < (2 : R)⁻¹ := inv_pos.mpr htwo_pos
  have hhalf_lt_one : (2 : R)⁻¹ < 1 := by
    by_contra hle
    rw [not_lt] at hle
    have hmul : (2 : R) * 1 ≤ (2 : R) * (2 : R)⁻¹ :=
      mul_le_mul_of_nonneg_left hle htwo_pos.le
    rw [mul_one, mul_inv_cancel₀ htwo_pos.ne', ← one_add_one_eq_two] at hmul
    exact (not_le_of_gt (lt_add_of_pos_left (1 : R) zero_lt_one)) hmul
  have : DenselyOrdered R := ⟨fun a b hab ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨a + (2 : R)⁻¹ * (b - a), ?_, ?_⟩
    · exact lt_add_of_pos_right a (mul_pos hhalf_pos hba)
    · have hmul : (2 : R)⁻¹ * (b - a) < 1 * (b - a) := mul_lt_mul_of_pos_right hhalf_lt_one hba
      rw [one_mul] at hmul
      calc a + (2 : R)⁻¹ * (b - a) < a + (b - a) := add_lt_add_right hmul a
        _ = b := add_sub_cancel a b⟩
  let _ : NeZero P.numVertices := P.neZero
  exact P.isSimple.three_le

/-- Every `DyckPolygon R` over a linearly ordered division ring `R` defines a
`CombinatorialDyckPolygon` in the Desarguesian affine plane `(R × R, LeftAffineLine R)`. -/
def DyckPolygon.toCombinatorial {R : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : DyckPolygon R) :
    CombinatorialDyckPolygon (R × R) (LeftAffineLine R) where
  numVertices := P.numVertices
  three_le := dyckPolygon_three_le P
  vertices := P.toPolygon
  hasNondegenerateEdges := P.isSimple.hasNondegenerateEdges

/-- Vertex count of `DyckPolygon.toCombinatorial`. -/
lemma DyckPolygon.toCombinatorial_numVertices {R : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : DyckPolygon R) :
    P.toCombinatorial.numVertices = P.numVertices := by
  unfold DyckPolygon.toCombinatorial; rfl

/-- Vertex map of `DyckPolygon.toCombinatorial`. -/
lemma DyckPolygon.toCombinatorial_vertices {R : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : DyckPolygon R) (i : Fin P.numVertices) :
    P.toCombinatorial.vertices (i.cast P.toCombinatorial_numVertices.symm) = P.toPolygon i := by
  unfold DyckPolygon.toCombinatorial; rfl

/-- Boundary adjacency graph of an `n`-gon (`n ≥ 3`): two distinct vertex indices `i ≠ j` are
adjacent when consecutive along the cyclic vertex order `finRotate n`. -/
def polygonVertexGraph (n : ℕ) (_hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (j = finRotate n i ∨ i = finRotate n j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `polygonVertexGraph`. -/
lemma polygonVertexGraph_adj {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (polygonVertexGraph n hn).Adj i j ↔ i ≠ j ∧ (j = finRotate n i ∨ i = finRotate n j) := by
  rfl

private lemma polygonVertexGraph_connected (n : ℕ) (hn : 3 ≤ n) :
    (polygonVertexGraph n hn).Connected := by
  have hne0 : 0 < n := by omega
  let _ : NeZero n := ⟨by omega⟩
  let G := polygonVertexGraph n hn
  have hwalk0 : ∀ (k : ℕ) (hk : k < n), G.Reachable ⟨0, hne0⟩ ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.refl (⟨0, hne0⟩ : Fin n)
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      refine (ih hk').trans (SimpleGraph.Adj.reachable ?_)
      have hne : (⟨k, hk'⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by
        intro h; exact Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg Fin.val h)
      refine ⟨hne, Or.inl ?_⟩
      ext
      rw [finRotate_apply]
      simp [Fin.val_add, Nat.mod_eq_of_lt hk]
  refine ⟨fun u v ↦ (hwalk0 u.1 u.2).symm.trans (hwalk0 v.1 v.2)⟩

/-- Graph-reachability half of Lemma 1 (L1195): in any `DyckPolygon R` over a linearly ordered
division ring `R`, any vertex is reachable from any other vertex along the polygon boundary. -/
theorem dyckPolygon_vertex_reachable {R : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : DyckPolygon R) :
    (polygonVertexGraph P.numVertices (dyckPolygon_three_le P)).Connected :=
  polygonVertexGraph_connected P.numVertices (dyckPolygon_three_le P)

/-- Graph-reachability half of Lemma 1 (L1195) in an arbitrary combinatorial Desarguesian affine
plane `(P, L)`. -/
theorem combinatorialDyckPolygon_vertex_reachable {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] (Q : CombinatorialDyckPolygon P L) :
    (polygonVertexGraph Q.numVertices Q.three_le).Connected :=
  polygonVertexGraph_connected Q.numVertices Q.three_le

private lemma triangle_of_det_ne {a b c : ℝ × ℝ}
    (hdet : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : g ⟨1, by decide⟩ • (b - a) + g ⟨2, by decide⟩ • (c - a) = 0 := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hsum := hg
    rw [huniv, Finset.sum_pair (by decide)] at hsum
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using hsum
  have hx := congrArg Prod.fst h1
  have hy := congrArg Prod.snd h1
  dsimp at hx hy
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have heq : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) *
        g ⟨1, by decide⟩ = 0 := by
      calc ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * g ⟨1, by decide⟩
          = (c.2 - a.2) * (g ⟨1, by decide⟩ * (b.1 - a.1) + g ⟨2, by decide⟩ * (c.1 - a.1)) -
              (c.1 - a.1) * (g ⟨1, by decide⟩ * (b.2 - a.2) +
                g ⟨2, by decide⟩ * (c.2 - a.2)) := by ring
        _ = (c.2 - a.2) * 0 - (c.1 - a.1) * 0 := by rw [hx, hy]
        _ = 0 := by ring
    exact (mul_eq_zero.mp heq).resolve_left hdet
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have heq : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) *
        g ⟨2, by decide⟩ = 0 := by
      calc ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * g ⟨2, by decide⟩
          = (b.1 - a.1) * (g ⟨1, by decide⟩ * (b.2 - a.2) + g ⟨2, by decide⟩ * (c.2 - a.2)) -
              (b.2 - a.2) * (g ⟨1, by decide⟩ * (b.1 - a.1) +
                g ⟨2, by decide⟩ * (c.1 - a.1)) := by ring
        _ = (b.1 - a.1) * 0 - (b.2 - a.2) * 0 := by rw [hy, hx]
        _ = 0 := by ring
    exact (mul_eq_zero.mp heq).resolve_left hdet
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hg1
  · exact hg2

/-- Example 3 (L1166, Fig. `3cycles.png`): three overlapping nondegenerate triangles
`(A, A - C, B₃)`, `(B, B - C, B₄)`, `(C, O, B₁)` in `(ℝ × ℝ, AffinePlaneLine ℝ)` with collinear
base vertices on the `x`-axis `ℓ^{OI}` and apexes `B₃, B₄, B₁` on `y = 1`. Note that L1171
misprints `cyc E₃` ending at `B` rather than returning to `C` as in Fig. `3cycles.png`. -/
def ex3Triangles :
    Affine.Triangle ℝ (ℝ × ℝ) × Affine.Triangle ℝ (ℝ × ℝ) × Affine.Triangle ℝ (ℝ × ℝ) :=
  (⟨![(3, 0), (-2, 0), (1, 1)], triangle_of_det_ne (by norm_num)⟩,
   ⟨![(4, 0), (-1, 0), (2, 1)], triangle_of_det_ne (by norm_num)⟩,
   ⟨![(5, 0), (0, 0), (3, 1)], triangle_of_det_ne (by norm_num)⟩)

/-- Definitional unfolding of `ex3Triangles` vertex coordinates. -/
lemma ex3Triangles_def :
    ex3Triangles.1.points = ![(3, 0), (-2, 0), (1, 1)] ∧
      ex3Triangles.2.1.points = ![(4, 0), (-1, 0), (2, 1)] ∧
      ex3Triangles.2.2.points = ![(5, 0), (0, 0), (3, 1)] :=
  ⟨rfl, rfl, rfl⟩

private lemma mem_xAxis_coord_iff {O I z : ℝ × ℝ} (hO : O = (0, 0)) (hI : I = (1, 0))
    (hOI : O ≠ I) : z ∈ lineOf (AffinePlaneLine ℝ) hOI ↔ z.2 = 0 := by
  let e := leftAffineIsoCoord ℝ
  have he_pt : ∀ p : ℝ × ℝ, e.pointEquiv p = p := fun p ↦ by
    rw [leftAffineIsoCoord_pointEquiv]; rfl
  have hL : e.lineEquiv (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm)) =
      lineOf (AffinePlaneLine ℝ) hOI := by
    apply eq_lineOf (h := hOI)
    · have h0 : e.pointEquiv O ∈
          e.lineEquiv (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm)) :=
        e.mem_iff.mpr ((LeftAffineLine.mem_mkDir _).mpr ⟨0, by simp⟩)
      rwa [he_pt O] at h0
    · have h1 : e.pointEquiv I ∈
          e.lineEquiv (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm)) :=
        e.mem_iff.mpr ((LeftAffineLine.mem_mkDir _).mpr ⟨1, by simp⟩)
      rwa [he_pt I] at h1
  rw [← hL]
  have hz_iff : z ∈ e.lineEquiv (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm)) ↔
      z ∈ LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm) := by
    calc z ∈ e.lineEquiv (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm))
        ↔ e.pointEquiv z ∈ e.lineEquiv
            (LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm)) := by rw [he_pt z]
      _ ↔ z ∈ LeftAffineLine.mkDir O (I - O) (sub_ne_zero.mpr hOI.symm) := e.mem_iff
  rw [hz_iff, LeftAffineLine.mem_mkDir]
  subst hO hI
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro hz; refine ⟨z.1, Prod.ext (by simp) (by simpa using hz)⟩

/-- Verification that the base vertices of `ex3Triangles` lie on `ℓ^{OI}` (and each triangle
defines a 3-vertex `DyckPolygon ℝ`), while the apex vertices `B₃, B₄, B₁` lie off `ℓ^{OI}`. -/
theorem ex3Triangles_collinear_and_offLine :
    let hOI : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by simp
    let lOI := lineOf (AffinePlaneLine ℝ) hOI
    let (E₁, E₂, E₃) := ex3Triangles
    (E₁.points 0 ∈ lOI ∧ E₁.points 1 ∈ lOI ∧ E₁.points 2 ∉ lOI) ∧
    (E₂.points 0 ∈ lOI ∧ E₂.points 1 ∈ lOI ∧ E₂.points 2 ∉ lOI) ∧
    (E₃.points 0 ∈ lOI ∧ E₃.points 1 ∈ lOI ∧ E₃.points 2 ∉ lOI) ∧
    (E₁.toSimplePolygon.numVertices = 3 ∧ E₂.toSimplePolygon.numVertices = 3 ∧
      E₃.toSimplePolygon.numVertices = 3) := by
  intro hOI lOI
  dsimp only [ex3Triangles, lOI]
  simp only [mem_xAxis_coord_iff rfl rfl hOI]
  simp only [Affine.Triangle.toSimplePolygon_numVertices]
  norm_num

end SoundDyckConstructions

section Section4Refutations

/-- Disproof of Definition 5 (L1190): for every nonempty type `β`, the free abelian group
`FreeAddGroup β` is infinite (hence cannot be a finite set of `n` elements). -/
theorem freeAddGroup_infinite_and_not_finite (β : Type*) [Nonempty β] :
    Infinite (FreeAddGroup β) ∧ ¬ Finite (FreeAddGroup β) := by
  obtain ⟨b⟩ := ‹Nonempty β›
  let φ : FreeAddGroup β →+ ℤ := FreeAddGroup.lift fun _ ↦ (1 : ℤ)
  have hsurj : Function.Surjective φ := fun z ↦
    ⟨z • FreeAddGroup.of b, by simp [φ, map_zsmul]⟩
  have hinf : Infinite (FreeAddGroup β) := Infinite.of_surjective φ hsurj
  exact ⟨hinf, fun _ ↦ not_finite (FreeAddGroup β)⟩

/-- Disproof of Definition 5 (L1190) for multiplicative free groups: whenever `β` has two
distinct generators `b₁ ≠ b₂`, `FreeGroup β` is infinite (not finite) and non-abelian. -/
theorem freeGroup_infinite_and_nonabelian (β : Type*) {b₁ b₂ : β} (hb : b₁ ≠ b₂) :
    Infinite (FreeGroup β) ∧ ¬ Finite (FreeGroup β) ∧
      FreeGroup.of b₁ * FreeGroup.of b₂ ≠ FreeGroup.of b₂ * FreeGroup.of b₁ := by
  let φ : FreeGroup β →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hsurj : Function.Surjective φ := fun z ↦
    ⟨FreeGroup.of b₁ ^ Multiplicative.toAdd z, by
      apply Multiplicative.toAdd.injective
      simp [φ, map_zpow]⟩
  have hinf : Infinite (FreeGroup β) := Infinite.of_surjective φ hsurj
  have hnoncomm : FreeGroup.of b₁ * FreeGroup.of b₂ ≠ FreeGroup.of b₂ * FreeGroup.of b₁ := by
    classical
    let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let ρ : FreeGroup β →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift fun b ↦ if b = b₁ then s₁ else s₂
    intro heq
    have hval := congrArg (fun g ↦ (ρ g) 0) heq
    have h1 : ρ (FreeGroup.of b₁) = s₁ := by simp [ρ]
    have h2 : ρ (FreeGroup.of b₂) = s₂ := by simp [ρ, hb.symm]
    rw [map_mul, map_mul, h1, h2] at hval
    have hneq : (s₁ * s₂) 0 ≠ (s₂ * s₁) 0 := by
      simp only [s₁, s₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      decide
    exact hneq hval
  exact ⟨hinf, fun _ ↦ not_finite (FreeGroup β), hnoncomm⟩

/-- An explicit 4-vertex simple polygon (`DyckPolygon ℝ`) in the Euclidean Desarguesian affine
plane `(ℝ × ℝ, AffinePlaneLine ℝ)` with vertices `(1, 0)`, `(2, 0)`, `(3, 0)`, `(0, 1)`. -/
def dyckQuad : DyckPolygon ℝ where
  numVertices := 4
  neZero := inferInstance
  toPolygon := ⟨![(1, 0), (2, 0), (3, 0), (0, 1)]⟩
  isSimple := by
    refine ⟨fun i ↦ ?_, fun i j x hij hi hj ↦ ?_⟩
    · fin_cases i <;> simp [finRotate_apply]
    · have hi' : ∃ s ∈ Set.Icc (0 : ℝ) 1,
          AffineMap.lineMap (![(1, 0), (2, 0), (3, 0), (0, 1)] i)
            (![(1, 0), (2, 0), (3, 0), (0, 1)] (finRotate 4 i)) s = x := hi
      have hj' : ∃ t ∈ Set.Icc (0 : ℝ) 1,
          AffineMap.lineMap (![(1, 0), (2, 0), (3, 0), (0, 1)] j)
            (![(1, 0), (2, 0), (3, 0), (0, 1)] (finRotate 4 j)) t = x := hj
      rcases hi' with ⟨s, ⟨hs0, hs1⟩, hxs⟩
      rcases hj' with ⟨t, ⟨ht0, ht1⟩, hxt⟩
      have hxy := hxs.trans hxt.symm
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      all_goals
        simp only [finRotate_apply, Fin.isValue, AffineMap.lineMap_apply_module] at hxy
      all_goals
        have hfx := congrArg Prod.fst hxy
        have hfy := congrArg Prod.snd hxy
        dsimp at hfx hfy
      · exact Or.inl ⟨by decide, by
          have : s = 1 := by linarith
          subst this; rw [← hxs]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exfalso; linarith
      · exact Or.inr ⟨by decide, by
          have : s = 0 := by linarith
          subst this; rw [← hxs]; simp [AffineMap.lineMap_apply_module]⟩
      · exact Or.inr ⟨by decide, by
          have : t = 1 := by linarith
          subst this; rw [← hxt]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exact Or.inl ⟨by decide, by
          have : s = 1 := by linarith
          subst this; rw [← hxs]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inr ⟨by decide, by
          have : t = 1 := by linarith
          subst this; rw [← hxt]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exact Or.inl ⟨by decide, by
          have : s = 1 := by linarith
          subst this; rw [← hxs]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exact Or.inl ⟨by decide, by
          have : s = 1 := by linarith
          subst this; rw [← hxs]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩
      · exfalso; linarith
      · exact Or.inr ⟨by decide, by
          have : t = 1 := by linarith
          subst this; rw [← hxt]; simp [finRotate_apply, AffineMap.lineMap_apply_module]⟩

/-- Definitional unfolding of `dyckQuad` vertex count and vertices. -/
lemma dyckQuad_def :
    dyckQuad.numVertices = 4 ∧
      dyckQuad.toPolygon 0 = (1, 0) ∧ dyckQuad.toPolygon 1 = (2, 0) ∧
      dyckQuad.toPolygon 2 = (3, 0) ∧ dyckQuad.toPolygon 3 = (0, 1) := by
  unfold dyckQuad
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first three vertices `A = (1, 0)`, `B = (2, 0)`, `C = (3, 0)` of `dyckQuad` are pairwise
distinct collinear points on the coordinate line `ℓ^{OI}` in the Desarguesian affine plane
`(ℝ × ℝ, AffinePlaneLine ℝ)`. -/
theorem dyckQuad_has_three_collinear_points :
    let hOI : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by simp
    let lOI := lineOf (AffinePlaneLine ℝ) hOI
    let A := dyckQuad.toPolygon 0
    let B := dyckQuad.toPolygon 1
    let C := dyckQuad.toPolygon 2
    A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A ∈ lOI ∧ B ∈ lOI ∧ C ∈ lOI := by
  intro hOI lOI A B C
  dsimp only [A, B, C, lOI]
  simp only [dyckQuad, mem_xAxis_coord_iff rfl rfl hOI]
  refine ⟨fun h ↦ by have := congrArg Prod.fst h; norm_num at this,
    fun h ↦ by have := congrArg Prod.fst h; norm_num at this,
    fun h ↦ by have := congrArg Prod.fst h; norm_num at this, rfl, rfl, rfl⟩

/-- Disproof of Theorem 20 (L1202, Abstract claim 4): in the Desarguesian affine plane
`(ℝ × ℝ, AffinePlaneLine ℝ)`, `dyckQuad` is a genuine simple Dyck polygon containing three
distinct collinear ratio points `A, B, C ∈ ℓ^{OI}`, yet its vertex `v = (0, 1)` does not lie on
`ℓ^{OI}` and cannot be written as ANY `ℤ`-linear combination `k₁ • A + k₂ • B + k₃ • C`, ANY
`ℝ`-linear combination `a • A + b • B + c • C`, or even inside the `ℝ`-linear span of all
points on `ℓ^{OI}`. -/
theorem dyckQuad_vertex_not_linear_comb_of_collinear :
    let hOI : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by simp
    let lOI := lineOf (AffinePlaneLine ℝ) hOI
    let A := dyckQuad.toPolygon 0
    let B := dyckQuad.toPolygon 1
    let C := dyckQuad.toPolygon 2
    let v := dyckQuad.toPolygon 3
    v ∉ lOI ∧
      (¬ ∃ k₁ k₂ k₃ : ℤ, v = k₁ • A + k₂ • B + k₃ • C) ∧
      (¬ ∃ a b c : ℝ, v = a • A + b • B + c • C) ∧
      v ∉ Submodule.span ℝ {p : ℝ × ℝ | p ∈ lOI} := by
  intro hOI lOI A B C v
  have hv_mem : v ∉ lOI := by
    dsimp only [v, lOI]
    rw [mem_xAxis_coord_iff rfl rfl hOI]
    simp [dyckQuad]
  have hv_int : ¬ ∃ k₁ k₂ k₃ : ℤ, v = k₁ • A + k₂ • B + k₃ • C := by
    rintro ⟨k₁, k₂, k₃, h⟩
    have hy := congrArg Prod.snd h
    simp [v, A, B, C, dyckQuad] at hy
  have hv_real : ¬ ∃ a b c : ℝ, v = a • A + b • B + c • C := by
    rintro ⟨a, b, c, h⟩
    have hy := congrArg Prod.snd h
    simp [v, A, B, C, dyckQuad] at hy
  have hv_span : v ∉ Submodule.span ℝ {p : ℝ × ℝ | p ∈ lOI} := by
    let kerY : Submodule ℝ (ℝ × ℝ) :=
      { carrier := {p : ℝ × ℝ | p.2 = 0}
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun c _ hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; simp [hx] }
    have hsub : Submodule.span ℝ {p : ℝ × ℝ | p ∈ lOI} ≤ kerY := by
      rw [Submodule.span_le]
      intro p hp
      dsimp only [lOI] at hp
      exact (mem_xAxis_coord_iff rfl rfl hOI).mp hp
    intro hv
    have hy : v.2 = 0 := hsub hv
    simp [v, dyckQuad] at hy
  exact ⟨hv_mem, hv_int, hv_real, hv_span⟩

/-- Disproof of the collinear integer-multiple step in Theorem 20 (L1208): even along the single
coordinate line `ℓ^{OI}`, `(√2, 0)` cannot be an integer multiple `k₁ • (1, 0)`. -/
theorem dyckSum_collinear_integer_coeff_false :
    let hOI : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by simp
    let lOI := lineOf (AffinePlaneLine ℝ) hOI
    let A : ℝ × ℝ := (1, 0)
    let B : ℝ × ℝ := (√2, 0)
    A ∈ lOI ∧ B ∈ lOI ∧ ¬ ∃ k₁ : ℤ, B = k₁ • A := by
  intro hOI lOI A B
  refine ⟨(mem_xAxis_coord_iff rfl rfl hOI).mpr rfl,
    (mem_xAxis_coord_iff rfl rfl hOI).mpr rfl, ?_⟩
  rintro ⟨k₁, h⟩
  have hx := congrArg Prod.fst h
  simp only [A, B, zsmul_eq_mul, Prod.smul_mk, mul_one] at hx
  exact irrational_sqrt_two ⟨k₁, hx.symm⟩

/-- Disproof of Definition 6 (L1232) and Lemma 5 (L1283–1288): in any additive group `G`
satisfying `∀ v : G, v + (-v) = v` (or even in any magma with identity `e` where
`v + inv v = e` and `v + inv v = v`), `G` collapses to a `Subsingleton`. -/
theorem dyck_add_neg_eq_self_collapse {G : Type*} [AddGroup G]
    (h : ∀ v : G, v + (-v) = v) : Subsingleton G := by
  refine ⟨fun a b ↦ ?_⟩
  have ha : (0 : G) = a := (add_neg_cancel a).symm.trans (h a)
  have hb : (0 : G) = b := (add_neg_cancel b).symm.trans (h b)
  exact ha.symm.trans hb

/-- Disproof of Lemma 4 (L1260), Lemma 5 (L1288), and L1297: in any additive group `G` where
`0 • v = v` (`0v = v`), `G` collapses to a `Subsingleton`. -/
theorem dyck_zsmul_zero_eq_self_collapse {G : Type*} [AddGroup G]
    (h : ∀ v : G, (0 : ℤ) • v = v) : Subsingleton G := by
  refine ⟨fun a b ↦ ?_⟩
  have ha : (0 : G) = a := (zero_zsmul a).symm.trans (h a)
  have hb : (0 : G) = b := (zero_zsmul b).symm.trans (h b)
  exact ha.symm.trans hb

/-- Disproof of Notation 3 (L1277): asserting `(0 : ℤ) • g = (0 : G) + (1 : ℤ) • g` in an
additive group forces `g = 0`, collapsing `G` to a `Subsingleton` when quantified over `g`. -/
theorem dyck_zsmul_zero_eq_one_trivial {G : Type*} [AddGroup G]
    (h : ∀ g : G, (0 : ℤ) • g = 0 + (1 : ℤ) • g) : Subsingleton G := by
  refine ⟨fun a b ↦ ?_⟩
  have ha : (0 : G) = a := by simpa using h a
  have hb : (0 : G) = b := by simpa using h b
  exact ha.symm.trans hb

private lemma polygon_nontrivial_from_three_le {P : Type*} (n : ℕ) (hn : 3 ≤ n)
    (v : Fin n → P) (hne0 : v ⟨0, by omega⟩ ≠ v (finRotate n ⟨0, by omega⟩)) :
    v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ ∧ Nontrivial (Fin n) ∧ Nontrivial (Set.range v) ∧
      (∀ (G : Type) [AddGroup G], Nontrivial G → ¬ ∀ x : G, x + (-x) = x) := by
  have hrot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hne : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := by simpa [hrot] using hne0
  have hfin : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  have hset : Nontrivial (Set.range v) :=
    ⟨⟨⟨v ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩, ⟨v ⟨1, by omega⟩, ⟨1, by omega⟩, rfl⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hno : ∀ (G : Type) [AddGroup G], Nontrivial G → ¬ ∀ x : G, x + (-x) = x := by
    intro G _ hnt hbad
    let _ := dyck_add_neg_eq_self_collapse hbad
    exact false_of_nontrivial_of_subsingleton (α := G)
  exact ⟨hne, hfin, hset, hno⟩

/-- Any `DyckPolygon R` over a linearly ordered division ring `R` has `≥ 3` vertices and at
least two distinct vertices (`P.toPolygon 0 ≠ P.toPolygon 1`), so neither `Fin P.numVertices`,
the vertex set `Set.range P.toPolygon`, nor any `FreeAddGroup β` (`[Nonempty β]`) can satisfy
`dyck_add_neg_eq_self_collapse` or `dyck_zsmul_zero_eq_self_collapse`. -/
theorem dyck_laws_contradict_polygon_nontrivial {R : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : DyckPolygon R) :
    3 ≤ P.numVertices ∧ P.toPolygon 0 ≠ P.toPolygon 1 ∧
      Nontrivial (Fin P.numVertices) ∧ Nontrivial (Set.range P.toPolygon) ∧
      (∀ (G : Type) [AddGroup G], Nontrivial G → ¬ ∀ v : G, v + (-v) = v) := by
  have hn : 3 ≤ P.numVertices := dyckPolygon_three_le P
  have hres := polygon_nontrivial_from_three_le P.numVertices hn P.toPolygon
    (P.isSimple.hasNondegenerateEdges ⟨0, by omega⟩)
  have h0eq : (0 : Fin P.numVertices) = ⟨0, by omega⟩ := by ext; rfl
  have h1eq : (1 : Fin P.numVertices) = ⟨1, by omega⟩ := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < P.numVertices by omega)]
  exact ⟨hn, by rw [h0eq, h1eq]; exact hres.1, hres.2⟩

/-- Combinatorial form of `dyck_laws_contradict_polygon_nontrivial` for any
`CombinatorialDyckPolygon P L` in an arbitrary Desarguesian affine plane `(P, L)`. -/
theorem combinatorialDyck_laws_contradict_polygon_nontrivial {P L : Type*} [Membership P L]
    [AffinePlane P L] [IsDesarguesian P L] (Q : CombinatorialDyckPolygon P L) :
    3 ≤ Q.numVertices ∧
      Q.vertices ⟨0, by have := Q.three_le; omega⟩ ≠
        Q.vertices ⟨1, by have := Q.three_le; omega⟩ ∧
      Nontrivial (Fin Q.numVertices) ∧ Nontrivial (Set.range Q.vertices) ∧
      (∀ (G : Type) [AddGroup G], Nontrivial G → ¬ ∀ v : G, v + (-v) = v) := by
  have hq : 3 ≤ Q.numVertices := Q.three_le
  exact ⟨hq, polygon_nontrivial_from_three_le Q.numVertices hq Q.vertices
    (Q.hasNondegenerateEdges ⟨0, by omega⟩)⟩

/-- Disproof of Lemma 3 (L1245): for every nonempty generator set `β`, the free magma
(free groupoid) `FreeMagma β` is NOT associative, hence cannot be a free semigroup. -/
theorem freeMagma_not_associative (β : Type*) [Nonempty β] :
    ¬ ∀ x y z : FreeMagma β, (x * y) * z = x * (y * z) := by
  obtain ⟨b⟩ := ‹Nonempty β›
  intro hassoc
  have h := hassoc (FreeMagma.of b) (FreeMagma.of b) (FreeMagma.of b)
  cases h

end Section4Refutations

section Section4NonVacuity

/-- Joint non-vacuity witness for Section 4 under standard Lean axioms: `(ℝ × ℝ, AffinePlaneLine ℝ)`
is a Desarguesian affine plane, `dyckQuad` is a genuine simple polygon (`DyckPolygon ℝ`) with 4
vertices (`≥ 3`), connected vertex graph, three distinct collinear vertices on `ℓ^{OI}`, and an
off-line vertex `∉ ℓ^{OI}`. -/
theorem dyckPolygon_standing_hypotheses_inhabited :
    IsDesarguesian (ℝ × ℝ) (AffinePlaneLine ℝ) ∧
      ∃ P : DyckPolygon ℝ,
        3 ≤ P.numVertices ∧
          (polygonVertexGraph P.numVertices (dyckPolygon_three_le P)).Connected ∧
          ∃ (O I : ℝ × ℝ) (hOI : O ≠ I),
            P.toPolygon 0 ∈ lineOf (AffinePlaneLine ℝ) hOI ∧
            P.toPolygon 1 ∈ lineOf (AffinePlaneLine ℝ) hOI ∧
            P.toPolygon 2 ∈ lineOf (AffinePlaneLine ℝ) hOI ∧
            P.toPolygon 3 ∉ lineOf (AffinePlaneLine ℝ) hOI := by
  refine ⟨euclideanAffinePlane_isDesarguesian, dyckQuad, dyckPolygon_three_le dyckQuad,
    dyckPolygon_vertex_reachable dyckQuad, (0, 0), (1, 0), by simp, ?_⟩
  have hcol := dyckQuad_has_three_collinear_points
  have hoff := dyckQuad_vertex_not_linear_comb_of_collinear
  exact ⟨hcol.2.2.2.1, hcol.2.2.2.2.1, hcol.2.2.2.2.2, hoff.1⟩

end Section4NonVacuity

end Papers.arxiv_2208_12745

end
