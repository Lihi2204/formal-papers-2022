module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryant Rosado Silva, Rodney Josué Biezuner,
   "Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$",
   arXiv:2201.06369v1, https://arxiv.org/abs/2201.06369v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06369.HausdorffMetric
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval

/-!
# Rectangles, Translations, and Hausdorff Distance Between Nested Rectangles

Lean 4 formalization of Section 2.2 and Lemmas 2.3.1–2.3.2 of Bryant Rosado Silva and
Rodney Josué Biezuner, *Path-Connectedness of the Hyperspace of Compact Subsets of
$\mathbb{R}^n$* (`arXiv:2201.06369v1`), developing axis-aligned rectangles and their vertices in
`EuclideanSpace ℝ (Fin n)`, translations on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`, the
translation path, and the exact Hausdorff distance formula for nested rectangles.

## Main declarations

- `Papers.arxiv_2201_06369.rectSet`, `Papers.arxiv_2201_06369.rect`: the closed axis-aligned
  rectangle $\prod_{i=1}^n [\min(x_i, y_i), \max(x_i, y_i)]$ in `EuclideanSpace ℝ (Fin n)` and
  its element in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`, with `rectSet_def`,
  `mem_rectSet_iff`, `isCompact_rectSet`, `nonempty_rectSet`, `left_mem_rectSet`,
  `right_mem_rectSet`, `rectSet_comm`, `coe_rect`, `mem_rect_iff`, `rect_comm`, `left_mem_rect`,
  `right_mem_rect`, and `rect_subset_rect_iff`.
- `Papers.arxiv_2201_06369.rectMinVertex`, `Papers.arxiv_2201_06369.rectMaxVertex`,
  `Papers.arxiv_2201_06369.IsRectVertex`: canonical minimal/maximal vertices and the general
  vertex predicate with `rectMinVertex_le_rectMaxVertex`, `rect_min_max`, `mem_rect_iff_of_le`,
  `isRectVertex_def`, `IsRectVertex.mem_rect`, `isRectVertex_left`, `isRectVertex_right`,
  `isRectVertex_rectMinVertex`, `isRectVertex_rectMaxVertex`, `isRectVertex_min_max_iff`, and
  `isRectVertex_iff_of_le`.
- `Papers.arxiv_2201_06369.translateSet`, `Papers.arxiv_2201_06369.translate`: translation of
  subsets and nonempty compact subsets of `EuclideanSpace ℝ (Fin n)`, with `translateSet_def`,
  `mem_translateSet_iff`, `coe_translate`, `mem_translate_iff`, `translate_zero`,
  `translate_add`, `rect_translate`, `exists_rect_superset`, and
  `exists_translated_rect_supersets`.
- `Papers.arxiv_2201_06369.translationFun`, `Papers.arxiv_2201_06369.translationPath`: the
  Lipschitz continuous translation path $t \mapsto A + t v$ in
  `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`, with `directedHausdorffDist_translate_le`,
  `hausdorffMetric_translate_le`, `lipschitzWith_translationFun`,
  `uniformContinuous_translationFun`, `translationFun_zero`, `translationFun_one`, and
  `translationPath_apply`.
- `Papers.arxiv_2201_06369.hausdorffMetric_rect_subset_eq`,
  `Papers.arxiv_2201_06369.exists_isRectVertex_hausdorffMetric_eq`,
  `Papers.arxiv_2201_06369.dlem_proof_partition_counterexample`: the exact Hausdorff distance
  between nested rectangles, realization by vertices of the two rectangles (for both `⊆` and `⊂`),
  and a planar witness for the index-partition slip in the paper's proof.

## Source correspondence

- `main.tex` Section 2.2 (Idea of the Proof, lines 506–562):
  - Definition 2.2.1 (lines 509–515): `rectSet`, `rect`, and vertex membership lemmas.
  - Remarks 2.2.2–2.2.3 (`\label{retn}`, lines 517–543): general `n : ℕ` (including degenerate
    rectangles and `n = 0`), `rectMinVertex`, `rectMaxVertex`, `rect_min_max`, and
    `mem_rect_iff_of_le`.
  - Definition 2.2.4 (lines 547–552): `translateSet`, `translate`, and algebraic properties.
  - Containment paragraph (line 561): `exists_rect_superset` and
    `exists_translated_rect_supersets`.
- `main.tex` Section 2.3 (Proof, lines 563–660):
  - Lemma 2.3.1 (`\label{translationpath}`, lines 565–589): `translationFun`,
    `hausdorffMetric_translate_le`, `lipschitzWith_translationFun`,
    `uniformContinuous_translationFun`, and `translationPath`.
  - Lemma 2.3.2 (`\label{dlem}`, lines 621–660): `hausdorffMetric_rect_subset_eq`,
    `hausdorffMetric_rect_of_subset`, `exists_isRectVertex_hausdorffMetric_eq_of_subset`,
    `exists_isRectVertex_hausdorffMetric_eq_coord`, `exists_isRectVertex_hausdorffMetric_eq`, and
    `dlem_proof_partition_counterexample`.

## Formalization notes

- In the proof of Lemma 2.3.2 (`\label{dlem}`, `main.tex` lines 629–659), the index sets
  $J_1, J_2 \subseteq \{1, \dots, n\}$ are introduced with strict lower bounds ($c^j < y^j \le a^j$
  and $b^k < y^k \le d^k$, where the first was presumably intended as $c^j \le y^j < a^j$), and
  line 656 asserts that one may choose $y \in C \setminus A$ so that
  $\{1, \dots, n\} = J_1 \cup J_2$.
  When $c^i = a^i$ and $b^i = d^i$ in some coordinate $i$, no $y \in C \setminus A$ can satisfy
  either inequality in coordinate $i$, as witnessed by `dlem_proof_partition_counterexample` for
  $A = [0, 1]^2 \subsetneq [0, 2] \times [0, 1] = C$ in $\mathbb{R}^2$. The statement of Lemma
  2.3.2 (`exists_isRectVertex_hausdorffMetric_eq`) remains true because choosing
  $y^i \in \{c^i, d^i\}$ to realize $\max(a^i - c^i, d^i - b^i)$ works without strictness.
-/

@[expose] public section

open Set TopologicalSpace unitInterval

namespace Papers.arxiv_2201_06369

section Rectangles

variable {n : ℕ}

/-- The closed axis-aligned rectangle spanned by `x` and `y` in `EuclideanSpace ℝ (Fin n)`,
consisting of points whose `i`-th coordinate lies between `min (x i) (y i)` and
`max (x i) (y i)`. -/
noncomputable def rectSet (x y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)}

/-- Unfolding identity for `rectSet`. -/
theorem rectSet_def (x y : EuclideanSpace ℝ (Fin n)) :
    rectSet x y = {z | ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)} :=
  rfl

/-- Membership characterization for `rectSet`. -/
@[simp, grind =]
theorem mem_rectSet_iff {x y z : EuclideanSpace ℝ (Fin n)} :
    z ∈ rectSet x y ↔ ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i) :=
  Iff.rfl

/-- Every axis-aligned rectangle `rectSet x y` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_rectSet (x y : EuclideanSpace ℝ (Fin n)) : IsCompact (rectSet x y) := by
  let box : Set (Fin n → ℝ) := Set.pi univ fun i ↦ Icc (min (x i) (y i)) (max (x i) (y i))
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : (EuclideanSpace.equiv (Fin n) ℝ).symm '' box = rectSet x y := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      exact hw i (mem_univ i)
    · intro hz
      refine ⟨fun i ↦ z i, fun i _ ↦ hz i, ?_⟩
      ext i
      rfl
  rw [← himg]
  exact hbox.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- The first defining vertex `x` belongs to `rectSet x y`. -/
theorem left_mem_rectSet (x y : EuclideanSpace ℝ (Fin n)) : x ∈ rectSet x y :=
  fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩

/-- The second defining vertex `y` belongs to `rectSet x y`. -/
theorem right_mem_rectSet (x y : EuclideanSpace ℝ (Fin n)) : y ∈ rectSet x y :=
  fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩

/-- Every axis-aligned rectangle `rectSet x y` is nonempty. -/
theorem nonempty_rectSet (x y : EuclideanSpace ℝ (Fin n)) : (rectSet x y).Nonempty :=
  ⟨x, left_mem_rectSet x y⟩

/-- Symmetry of `rectSet` in its two defining vertices. -/
theorem rectSet_comm (x y : EuclideanSpace ℝ (Fin n)) : rectSet x y = rectSet y x := by
  ext z
  simp [min_comm, max_comm]

/-- The closed axis-aligned rectangle spanned by `x` and `y` in `EuclideanSpace ℝ (Fin n)`
as an element of `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def rect (x y : EuclideanSpace ℝ (Fin n)) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨rectSet x y, isCompact_rectSet x y⟩, nonempty_rectSet x y⟩

/-- Carrier-set unfolding identity for `rect`. -/
theorem coe_rect (x y : EuclideanSpace ℝ (Fin n)) :
    (rect x y : Set (EuclideanSpace ℝ (Fin n))) = rectSet x y :=
  rfl

/-- Membership characterization for `rect`. -/
@[simp, grind =]
theorem mem_rect_iff {x y z : EuclideanSpace ℝ (Fin n)} :
    z ∈ rect x y ↔ ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i) :=
  Iff.rfl

/-- Symmetry of `rect` in its two defining vertices. -/
theorem rect_comm (x y : EuclideanSpace ℝ (Fin n)) : rect x y = rect y x :=
  NonemptyCompacts.ext (rectSet_comm x y)

/-- The first defining vertex `x` belongs to `rect x y`. -/
theorem left_mem_rect (x y : EuclideanSpace ℝ (Fin n)) : x ∈ rect x y :=
  left_mem_rectSet x y

/-- The second defining vertex `y` belongs to `rect x y`. -/
theorem right_mem_rect (x y : EuclideanSpace ℝ (Fin n)) : y ∈ rect x y :=
  right_mem_rectSet x y

/-- The canonical minimal-coordinate vertex of the rectangle spanned by `x` and `y`. -/
noncomputable def rectMinVertex (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ min (x i) (y i))

/-- The canonical maximal-coordinate vertex of the rectangle spanned by `x` and `y`. -/
noncomputable def rectMaxVertex (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (x i) (y i))

/-- Coordinate evaluation of `rectMinVertex`. -/
@[simp]
theorem rectMinVertex_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    rectMinVertex x y i = min (x i) (y i) :=
  rfl

/-- Coordinate evaluation of `rectMaxVertex`. -/
@[simp]
theorem rectMaxVertex_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    rectMaxVertex x y i = max (x i) (y i) :=
  rfl

/-- Every coordinate of `rectMinVertex x y` is at most the corresponding coordinate of
`rectMaxVertex x y`. -/
theorem rectMinVertex_le_rectMaxVertex (x y : EuclideanSpace ℝ (Fin n)) :
    ∀ i, rectMinVertex x y i ≤ rectMaxVertex x y i :=
  fun _ ↦ min_le_max

/-- Rewriting a rectangle using its canonical minimal and maximal vertices leaves it unchanged. -/
theorem rect_min_max (x y : EuclideanSpace ℝ (Fin n)) :
    rect (rectMinVertex x y) (rectMaxVertex x y) = rect x y := by
  ext z
  simp

/-- Simplified membership characterization for `rect m M` when `m` is coordinatewise below `M`. -/
theorem mem_rect_iff_of_le {m M z : EuclideanSpace ℝ (Fin n)} (h : ∀ i, m i ≤ M i) :
    z ∈ rect m M ↔ ∀ i, m i ≤ z i ∧ z i ≤ M i := by
  simp [min_eq_left (h _), max_eq_right (h _)]

/-- Inclusion of rectangles in terms of coordinatewise minimum and maximum bounds. -/
theorem rect_subset_rect_iff {a b c d : EuclideanSpace ℝ (Fin n)} :
    (rect a b : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect c d ↔
      ∀ i, min (c i) (d i) ≤ min (a i) (b i) ∧ max (a i) (b i) ≤ max (c i) (d i) := by
  constructor
  · intro hsub i
    have hmin : rectMinVertex a b ∈ rect c d :=
      hsub (mem_rect_iff.mpr fun _ ↦ ⟨le_rfl, min_le_max⟩)
    have hmax : rectMaxVertex a b ∈ rect c d :=
      hsub (mem_rect_iff.mpr fun _ ↦ ⟨min_le_max, le_rfl⟩)
    rw [mem_rect_iff] at hmin hmax
    exact ⟨(hmin i).1, (hmax i).2⟩
  · intro hbounds z hz
    rw [SetLike.mem_coe, mem_rect_iff] at hz ⊢
    intro i
    exact ⟨(hbounds i).1.trans (hz i).1, (hz i).2.trans (hbounds i).2⟩

/-- Predicate asserting that `v` is a vertex of the rectangle spanned by `x` and `y`. -/
def IsRectVertex (x y v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, v i = min (x i) (y i) ∨ v i = max (x i) (y i)

/-- Unfolding equivalence for `IsRectVertex`. -/
theorem isRectVertex_def (x y v : EuclideanSpace ℝ (Fin n)) :
    IsRectVertex x y v ↔ ∀ i, v i = min (x i) (y i) ∨ v i = max (x i) (y i) :=
  Iff.rfl

/-- Every vertex of a rectangle belongs to that rectangle. -/
theorem IsRectVertex.mem_rect {x y v : EuclideanSpace ℝ (Fin n)} (hv : IsRectVertex x y v) :
    v ∈ rect x y := by
  rw [mem_rect_iff]
  intro i
  rcases hv i with h | h <;> rw [h]
  · exact ⟨le_rfl, min_le_max⟩
  · exact ⟨min_le_max, le_rfl⟩

/-- The first defining point `x` is a vertex of `rect x y`. -/
theorem isRectVertex_left (x y : EuclideanSpace ℝ (Fin n)) : IsRectVertex x y x := by
  intro i
  rcases le_total (x i) (y i) with h | h
  · exact Or.inl (min_eq_left h).symm
  · exact Or.inr (max_eq_left h).symm

/-- The second defining point `y` is a vertex of `rect x y`. -/
theorem isRectVertex_right (x y : EuclideanSpace ℝ (Fin n)) : IsRectVertex x y y := by
  intro i
  rcases le_total (x i) (y i) with h | h
  · exact Or.inr (max_eq_right h).symm
  · exact Or.inl (min_eq_right h).symm

/-- The canonical minimal vertex `rectMinVertex x y` is a vertex of `rect x y`. -/
theorem isRectVertex_rectMinVertex (x y : EuclideanSpace ℝ (Fin n)) :
    IsRectVertex x y (rectMinVertex x y) :=
  fun _ ↦ Or.inl rfl

/-- The canonical maximal vertex `rectMaxVertex x y` is a vertex of `rect x y`. -/
theorem isRectVertex_rectMaxVertex (x y : EuclideanSpace ℝ (Fin n)) :
    IsRectVertex x y (rectMaxVertex x y) :=
  fun _ ↦ Or.inr rfl

/-- Being a vertex is preserved when replacing defining points with `rectMinVertex` and
`rectMaxVertex`. -/
theorem isRectVertex_min_max_iff (x y v : EuclideanSpace ℝ (Fin n)) :
    IsRectVertex (rectMinVertex x y) (rectMaxVertex x y) v ↔ IsRectVertex x y v := by
  simp [IsRectVertex]

/-- Simplified vertex characterization for `rect m M` when `m` is coordinatewise below `M`. -/
theorem isRectVertex_iff_of_le {m M v : EuclideanSpace ℝ (Fin n)} (h : ∀ i, m i ≤ M i) :
    IsRectVertex m M v ↔ ∀ i, v i = m i ∨ v i = M i := by
  simp [IsRectVertex, min_eq_left (h _), max_eq_right (h _)]

end Rectangles

section Translations

variable {n : ℕ}

/-- The translate of a subset `A` of `EuclideanSpace ℝ (Fin n)` by a vector `v`, namely
`{a + v | a ∈ A}`. -/
def translateSet (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (· + v) '' A

/-- Unfolding identity for `translateSet`. -/
theorem translateSet_def (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    translateSet A v = (· + v) '' A :=
  rfl

/-- Membership characterization for `translateSet`. -/
@[simp, grind =]
theorem mem_translateSet_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {v y : EuclideanSpace ℝ (Fin n)} :
    y ∈ translateSet A v ↔ y - v ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hy
    exact ⟨y - v, hy, sub_add_cancel y v⟩

/-- The translate of a nonempty compact subset `A` of `EuclideanSpace ℝ (Fin n)` by `v` as an
element of `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
def translate (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) where
  carrier := translateSet (A : Set (EuclideanSpace ℝ (Fin n))) v
  isCompact' := A.isCompact.image (continuous_id.add continuous_const)
  nonempty' := A.nonempty.image (· + v)

/-- Carrier-set unfolding identity for `translate`. -/
theorem coe_translate (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    (translate A v : Set (EuclideanSpace ℝ (Fin n))) =
      translateSet (A : Set (EuclideanSpace ℝ (Fin n))) v :=
  rfl

/-- Membership characterization for `translate`. -/
@[simp, grind =]
theorem mem_translate_iff {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {v y : EuclideanSpace ℝ (Fin n)} :
    y ∈ translate A v ↔ y - v ∈ A :=
  mem_translateSet_iff

/-- Translating by the zero vector leaves a nonempty compact set unchanged. -/
@[simp]
theorem translate_zero (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :
    translate A 0 = A := by
  ext y
  simp

/-- Iterated translations add their translation vectors. -/
theorem translate_add (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)) :
    translate (translate A u) v = translate A (u + v) := by
  ext y
  simp [sub_sub, add_comm]

/-- Translating a rectangle shifts both defining vertices by the translation vector. -/
theorem rect_translate (x y v : EuclideanSpace ℝ (Fin n)) :
    translate (rect x y) v = rect (x + v) (y + v) := by
  ext z
  simp only [SetLike.mem_coe, mem_translate_iff, mem_rect_iff]
  refine forall_congr' fun i ↦ ?_
  change min (x i) (y i) ≤ z i - v i ∧ z i - v i ≤ max (x i) (y i) ↔
    min (x i + v i) (y i + v i) ≤ z i ∧ z i ≤ max (x i + v i) (y i + v i)
  rw [sub_le_iff_le_add, le_sub_iff_add_le, min_add_add_right, max_add_add_right]

/-- Every nonempty compact subset of `EuclideanSpace ℝ (Fin n)` is contained in a rectangle
with ordered defining vertices. -/
theorem exists_rect_superset (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :
    ∃ m M : EuclideanSpace ℝ (Fin n),
      (∀ i, m i ≤ M i) ∧ (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M := by
  let S : Fin n → Set ℝ := fun i ↦ (fun a : EuclideanSpace ℝ (Fin n) ↦ a i) '' (A : Set _)
  have hS_cpt : ∀ i, IsCompact (S i) := fun i ↦
    A.isCompact.image (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ sInf (S i)
  let M : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ sSup (S i)
  have hm_le : ∀ a ∈ A, ∀ i, m i ≤ a i := fun a ha i ↦
    csInf_le (hS_cpt i).bddBelow ⟨a, ha, rfl⟩
  have hle_M : ∀ a ∈ A, ∀ i, a i ≤ M i := fun a ha i ↦
    le_csSup (hS_cpt i).bddAbove ⟨a, ha, rfl⟩
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have hmM : ∀ i, m i ≤ M i := fun i ↦ (hm_le a₀ ha₀ i).trans (hle_M a₀ ha₀ i)
  refine ⟨m, M, hmM, fun a ha ↦ ?_⟩
  rw [SetLike.mem_coe, mem_rect_iff_of_le hmM]
  exact fun i ↦ ⟨hm_le a ha i, hle_M a ha i⟩

/-- Any two nonempty compact subsets of `EuclideanSpace ℝ (Fin n)` are contained in rectangles
such that the second rectangle is a translate of the first. -/
theorem exists_translated_rect_supersets
    (A B : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :
    ∃ mA MA mB MB v : EuclideanSpace ℝ (Fin n), (∀ i, mA i ≤ MA i) ∧ (∀ i, mB i ≤ MB i) ∧
      (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect mA MA ∧
      (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect mB MB ∧
      rect mB MB = translate (rect mA MA) v := by
  obtain ⟨m₀, M₀, hmM₀, hA⟩ := exists_rect_superset A
  obtain ⟨m₁, M₁, hmM₁, hB⟩ := exists_rect_superset B
  let L : Fin n → ℝ := fun i ↦ max (M₀ i - m₀ i) (M₁ i - m₁ i)
  let MA : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ m₀ i + L i
  let MB : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ m₁ i + L i
  let v : EuclideanSpace ℝ (Fin n) := m₁ - m₀
  have hL₀ : ∀ i, M₀ i - m₀ i ≤ L i := fun i ↦ le_max_left _ _
  have hL₁ : ∀ i, M₁ i - m₁ i ≤ L i := fun i ↦ le_max_right _ _
  have hmA : ∀ i, m₀ i ≤ MA i := fun i ↦ by
    have : 0 ≤ L i := (sub_nonneg.mpr (hmM₀ i)).trans (hL₀ i)
    exact le_add_of_nonneg_right this
  have hmB : ∀ i, m₁ i ≤ MB i := fun i ↦ by
    have : 0 ≤ L i := (sub_nonneg.mpr (hmM₁ i)).trans (hL₁ i)
    exact le_add_of_nonneg_right this
  refine ⟨m₀, MA, m₁, MB, v, hmA, hmB, ?_, ?_, ?_⟩
  · intro a ha
    have ha₀ := hA ha
    rw [SetLike.mem_coe, mem_rect_iff_of_le hmM₀] at ha₀
    rw [SetLike.mem_coe, mem_rect_iff_of_le hmA]
    intro i
    refine ⟨(ha₀ i).1, ?_⟩
    have := hL₀ i
    dsimp [MA]
    linarith [(ha₀ i).2]
  · intro b hb
    have hb₁ := hB hb
    rw [SetLike.mem_coe, mem_rect_iff_of_le hmM₁] at hb₁
    rw [SetLike.mem_coe, mem_rect_iff_of_le hmB]
    intro i
    refine ⟨(hb₁ i).1, ?_⟩
    have := hL₁ i
    dsimp [MB]
    linarith [(hb₁ i).2]
  · rw [rect_translate]
    congr 1
    · ext i
      simp [v]
    · ext i
      dsimp [MA, MB, v]
      ring

end Translations

section TranslationPath

variable {n : ℕ}

/-- The translation map $t \mapsto A + t v$ from `unitInterval` into
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def translationFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    unitInterval → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  fun t ↦ translate A ((t : ℝ) • v)

/-- Unfolding identity for `translationFun`. -/
theorem translationFun_def (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    translationFun A v t = translate A ((t : ℝ) • v) :=
  rfl

/-- Directed Hausdorff distance between two translates of the same nonempty compact set is bounded
by the Euclidean distance between the translation vectors. -/
theorem directedHausdorffDist_translate_le
    (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (u w : EuclideanSpace ℝ (Fin n)) :
    directedHausdorffDist (translate A u) (translate A w) ≤ dist u w := by
  rw [directedHausdorffDist_le_iff]
  intro x hx
  rw [mem_translate_iff] at hx
  have hw : (x - u) + w ∈ translate A w := by
    rw [mem_translate_iff, add_sub_cancel_right]
    exact hx
  refine (pointSetDist_le_dist hw).trans_eq ?_
  rw [dist_eq_norm]
  have hsub : x - ((x - u) + w) = u - w := by abel
  rw [hsub, ← dist_eq_norm]

/-- Hausdorff distance between two translates of the same nonempty compact set is bounded by the
Euclidean distance between the translation vectors. -/
theorem hausdorffMetric_translate_le
    (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (u w : EuclideanSpace ℝ (Fin n)) :
    hausdorffMetric (translate A u) (translate A w) ≤ dist u w := by
  rw [hausdorffMetric_def]
  exact max_le (directedHausdorffDist_translate_le A u w)
    ((directedHausdorffDist_translate_le A w u).trans_eq (dist_comm w u))

/-- The translation map `translationFun A v` is Lipschitz continuous with constant `‖v‖₊`. -/
theorem lipschitzWith_translationFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ‖v‖₊ (translationFun A v) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [← hausdorffMetric_eq_dist]
  refine (hausdorffMetric_translate_le A ((t₁ : ℝ) • v) ((t₂ : ℝ) • v)).trans_eq ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm, ← Real.dist_eq,
    Subtype.dist_eq, coe_nnNorm]

/-- The translation map `translationFun A v` is uniformly continuous on `unitInterval`. -/
theorem uniformContinuous_translationFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    UniformContinuous (translationFun A v) :=
  (lipschitzWith_translationFun A v).uniformContinuous

/-- At `t = 0`, the translation map evaluates to `A`. -/
@[simp]
theorem translationFun_zero (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    translationFun A v 0 = A := by
  simp [translationFun]

/-- At `t = 1`, the translation map evaluates to `translate A v`. -/
@[simp]
theorem translationFun_one (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    translationFun A v 1 = translate A v := by
  simp [translationFun]

/-- The translation path connecting `A` to `translate A v` in
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def translationPath (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    Path A (translate A v) where
  toFun := translationFun A v
  continuous_toFun := (uniformContinuous_translationFun A v).continuous
  source' := translationFun_zero A v
  target' := translationFun_one A v

/-- Evaluation formula for `translationPath`. -/
@[simp]
theorem translationPath_apply (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    translationPath A v t = translate A ((t : ℝ) • v) :=
  rfl

end TranslationPath

section NestedRectangles

variable {n : ℕ}

private lemma rect_subset_witness_aux {m a b M : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i, m i ≤ a i ∧ a i ≤ b i ∧ b i ≤ M i) :
    let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ if M i - b i ≤ a i - m i then a i else b i)
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ if M i - b i ≤ a i - m i then m i else M i)
    IsRectVertex a b x ∧ IsRectVertex m M y ∧
      hausdorffMetric (rect a b) (rect m M) =
        √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) ∧
      dist x y = √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) ∧
      ∀ i, |x i - y i| = max (a i - m i) (M i - b i) := by
  intro x y
  have hab : ∀ i, a i ≤ b i := fun i ↦ (h i).2.1
  have hmM : ∀ i, m i ≤ M i := fun i ↦ (h i).1.trans ((h i).2.1.trans (h i).2.2)
  have hx_vtx : IsRectVertex a b x := by
    rw [isRectVertex_iff_of_le hab]
    intro i
    dsimp [x]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hy_vtx : IsRectVertex m M y := by
    rw [isRectVertex_iff_of_le hmM]
    intro i
    dsimp [y]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcoord : ∀ i, |x i - y i| = max (a i - m i) (M i - b i) := by
    intro i
    obtain ⟨hma, _, hbM⟩ := h i
    dsimp [x, y]
    split_ifs with hcmp
    · rw [max_eq_left hcmp, abs_of_nonneg (sub_nonneg.mpr hma)]
    · rw [max_eq_right (le_of_not_ge hcmp), abs_of_nonpos (sub_nonpos.mpr hbM), neg_sub]
  have hdist : dist x y = √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Real.dist_eq, hcoord i]
  have hAB0 : directedHausdorffDist (rect a b) (rect m M) = 0 := by
    refine le_antisymm ?_ (directedHausdorffDist_nonneg _ _)
    rw [directedHausdorffDist_le_iff]
    intro z hz
    rw [mem_rect_iff_of_le hab] at hz
    have hzM : z ∈ rect m M := (mem_rect_iff_of_le hmM).mpr fun i ↦
      ⟨(h i).1.trans (hz i).1, (hz i).2.trans (h i).2.2⟩
    exact (pointSetDist_le_dist hzM).trans_eq (dist_self z)
  have hCA_le : directedHausdorffDist (rect m M) (rect a b) ≤
      √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) := by
    rw [directedHausdorffDist_le_iff]
    intro z hz
    rw [mem_rect_iff_of_le hmM] at hz
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max (a i) (min (b i) (z i)))
    have hp : p ∈ rect a b := by
      rw [mem_rect_iff_of_le hab]
      intro i
      exact ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
    refine (pointSetDist_le_dist hp).trans ?_
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨hma, h_ab, hbM⟩ := h i
    obtain ⟨hmz, hzM⟩ := hz i
    have hmax0 : 0 ≤ max (a i - m i) (M i - b i) := le_max_of_le_left (sub_nonneg.mpr hma)
    have h_abs : |z i - p i| ≤ max (a i - m i) (M i - b i) := by
      dsimp [p]
      rcases le_total (z i) (a i) with hza | haz
      · have hzb : z i ≤ b i := hza.trans h_ab
        rw [min_eq_right hzb, max_eq_left hza, abs_of_nonpos (sub_nonpos.mpr hza), neg_sub]
        exact (sub_le_sub_left hmz _).trans (le_max_left _ _)
      · rcases le_total (z i) (b i) with hzb | hbz
        · rw [min_eq_right hzb, max_eq_right haz, sub_self, abs_zero]
          exact hmax0
        · rw [min_eq_left hbz, max_eq_right h_ab, abs_of_nonneg (sub_nonneg.mpr hbz)]
          exact (sub_le_sub_right hzM _).trans (le_max_right _ _)
    rw [Real.dist_eq]
    exact (sq_le_sq₀ (abs_nonneg _) hmax0).mpr h_abs
  have hCA_ge : √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) ≤
      directedHausdorffDist (rect m M) (rect a b) := by
    have hpt : √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) ≤
        pointSetDist y (rect a b) := by
      rw [le_pointSetDist]
      intro z hz
      rw [mem_rect_iff_of_le hab] at hz
      rw [EuclideanSpace.dist_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨hma, _, hbM⟩ := h i
      obtain ⟨haz, hzb⟩ := hz i
      have hmax0 : 0 ≤ max (a i - m i) (M i - b i) := le_max_of_le_left (sub_nonneg.mpr hma)
      have h_abs : max (a i - m i) (M i - b i) ≤ |y i - z i| := by
        dsimp [y]
        split_ifs with hcmp
        · rw [max_eq_left hcmp, abs_sub_comm]
          exact (sub_le_sub_right haz _).trans (le_abs_self _)
        · rw [max_eq_right (le_of_not_ge hcmp)]
          exact (sub_le_sub_left hzb _).trans (le_abs_self _)
      rw [Real.dist_eq]
      exact (sq_le_sq₀ hmax0 (abs_nonneg _)).mpr h_abs
    exact hpt.trans (pointSetDist_le_directedHausdorffDist hy_vtx.mem_rect)
  have hCA : directedHausdorffDist (rect m M) (rect a b) =
      √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) :=
    le_antisymm hCA_le hCA_ge
  refine ⟨hx_vtx, hy_vtx, ?_, hdist, hcoord⟩
  rw [hausdorffMetric_def, hAB0, max_eq_right (directedHausdorffDist_nonneg _ _), hCA]

/-- Exact Hausdorff distance formula between nested rectangles `rect a b ⊆ rect m M` when
`m i ≤ a i ≤ b i ≤ M i` in every coordinate. -/
theorem hausdorffMetric_rect_subset_eq {m a b M : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i, m i ≤ a i ∧ a i ≤ b i ∧ b i ≤ M i) :
    hausdorffMetric (rect a b) (rect m M) =
      √(∑ i : Fin n, (max (a i - m i) (M i - b i)) ^ 2) :=
  (rect_subset_witness_aux h).2.2.1

/-- Exact Hausdorff distance formula between nested rectangles `rect a b ⊆ rect c d` for arbitrary
defining vertices. -/
theorem hausdorffMetric_rect_of_subset {a b c d : EuclideanSpace ℝ (Fin n)}
    (hsub : (rect a b : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect c d) :
    hausdorffMetric (rect a b) (rect c d) =
      √(∑ i : Fin n,
        (max (min (a i) (b i) - min (c i) (d i)) (max (c i) (d i) - max (a i) (b i))) ^ 2) := by
  have hbounds := rect_subset_rect_iff.mp hsub
  have hord : ∀ i, rectMinVertex c d i ≤ rectMinVertex a b i ∧
      rectMinVertex a b i ≤ rectMaxVertex a b i ∧
      rectMaxVertex a b i ≤ rectMaxVertex c d i :=
    fun i ↦ ⟨(hbounds i).1, min_le_max, (hbounds i).2⟩
  rw [← rect_min_max a b, ← rect_min_max c d]
  exact hausdorffMetric_rect_subset_eq hord

/-- For any two nested rectangles `rect a b ⊆ rect c d`, there exist vertices `x` of `rect a b`
and `y` of `rect c d` realizing the Hausdorff distance and the coordinatewise gap formula. -/
theorem exists_isRectVertex_hausdorffMetric_eq_coord {a b c d : EuclideanSpace ℝ (Fin n)}
    (hsub : (rect a b : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect c d) :
    ∃ x y, IsRectVertex a b x ∧ IsRectVertex c d y ∧
      hausdorffMetric (rect a b) (rect c d) = dist x y ∧
      ∀ i, |x i - y i| =
        max (min (a i) (b i) - min (c i) (d i)) (max (c i) (d i) - max (a i) (b i)) := by
  have hbounds := rect_subset_rect_iff.mp hsub
  have hord : ∀ i, rectMinVertex c d i ≤ rectMinVertex a b i ∧
      rectMinVertex a b i ≤ rectMaxVertex a b i ∧
      rectMaxVertex a b i ≤ rectMaxVertex c d i :=
    fun i ↦ ⟨(hbounds i).1, min_le_max, (hbounds i).2⟩
  obtain ⟨hx_vtx, hy_vtx, hhm, hdist, hcoord⟩ := rect_subset_witness_aux hord
  refine ⟨_, _, (isRectVertex_min_max_iff a b _).mp hx_vtx,
    (isRectVertex_min_max_iff c d _).mp hy_vtx, ?_, hcoord⟩
  rw [← rect_min_max a b, ← rect_min_max c d, hhm, hdist]

/-- Non-strict nested-rectangle vertex realization: if `rect a b ⊆ rect c d`, then there exist
vertices `x` of `rect a b` and `y` of `rect c d` such that
`hausdorffMetric (rect a b) (rect c d) = dist x y`. -/
theorem exists_isRectVertex_hausdorffMetric_eq_of_subset {a b c d : EuclideanSpace ℝ (Fin n)}
    (hsub : (rect a b : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect c d) :
    ∃ x y, IsRectVertex a b x ∧ IsRectVertex c d y ∧
      hausdorffMetric (rect a b) (rect c d) = dist x y := by
  obtain ⟨x, y, hx, hy, hxy, _⟩ := exists_isRectVertex_hausdorffMetric_eq_coord hsub
  exact ⟨x, y, hx, hy, hxy⟩

/-- Nested-rectangle vertex realization: if `rect a b ⊂ rect c d`, then there exist vertices `x`
of `rect a b` and `y` of `rect c d` such that
`hausdorffMetric (rect a b) (rect c d) = dist x y`. -/
theorem exists_isRectVertex_hausdorffMetric_eq {a b c d : EuclideanSpace ℝ (Fin n)}
    (hssub : (rect a b : Set (EuclideanSpace ℝ (Fin n))) ⊂ rect c d) :
    ∃ x y, IsRectVertex a b x ∧ IsRectVertex c d y ∧
      hausdorffMetric (rect a b) (rect c d) = dist x y :=
  exists_isRectVertex_hausdorffMetric_eq_of_subset hssub.subset

/-- Witness for the index-partition gap in the nested-rectangle vertex proof: for
$A = \mathrm{rect}\,(0, 0)\,(1, 1) \subsetneq \mathrm{rect}\,(0, 0)\,(2, 1) = C$ in
$\mathbb{R}^2$, no $y \in C \setminus A$ satisfies $c_1 < y_1 \le a_1$ or $b_1 < y_1 \le d_1$
(since $c_1 = a_1 = 0$ and $b_1 = d_1 = 1$), even though the Hausdorff distance between $A$ and
$C$ is still realized by a pair of vertices. -/
theorem dlem_proof_partition_counterexample :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    ((rect a b : Set (EuclideanSpace ℝ (Fin 2))) ⊂
        (rect c d : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ y ∈ (rect c d : Set (EuclideanSpace ℝ (Fin 2))) \
          (rect a b : Set (EuclideanSpace ℝ (Fin 2))),
        ¬(c 1 < y 1 ∧ y 1 ≤ a 1) ∧ ¬(b 1 < y 1 ∧ y 1 ≤ d 1)) ∧
      (∃ x y, IsRectVertex a b x ∧ IsRectVertex c d y ∧
        hausdorffMetric (rect a b) (rect c d) = dist x y) := by
  intro a b c d
  have hsub : (rect a b : Set (EuclideanSpace ℝ (Fin 2))) ⊆ rect c d := by
    rw [rect_subset_rect_iff]
    intro i
    fin_cases i <;> norm_num [a, b, c, d]
  have hnot_sub : ¬((rect c d : Set (EuclideanSpace ℝ (Fin 2))) ⊆ rect a b) := by
    intro h
    have hd := h (right_mem_rect c d)
    rw [SetLike.mem_coe, mem_rect_iff] at hd
    have h0 := hd 0
    norm_num [a, b, c, d] at h0
  have hssub : (rect a b : Set (EuclideanSpace ℝ (Fin 2))) ⊂ rect c d := ⟨hsub, hnot_sub⟩
  refine ⟨hssub, ?_, exists_isRectVertex_hausdorffMetric_eq hssub⟩
  intro y _
  constructor <;> rintro ⟨h1, h2⟩ <;> norm_num [a, b, c, d] at h1 h2 <;> linarith

end NestedRectangles

end Papers.arxiv_2201_06369
