module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.WalkPaths
public import Papers.arxiv_2201_11505.PetersenModels

import Mathlib.Tactic.FinCases

/-!
# $\mathcal{P}^2$ Automorphisms, Model Path Lifting, and $1$-$3$ Handle Analysis

Symmetry automorphisms and induced-path lifting for `petersenTwoModel`, together with the
$1$-$3$ handle, strong parity star-cutset, unique-neighbor (Step (4)), and final case-elimination
machinery for Theorem `P-2` of Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of
Plummer and Zha* (`arXiv:2201.11505`, lines 599–747 of `main.tex`).

## Main declarations

- `Papers.arxiv_2201_11505.petersenTwoModelRot`,
  `Papers.arxiv_2201_11505.petersenTwoModelRefl02`,
  `Papers.arxiv_2201_11505.exists_petersenTwoModel_iso_of_not_isLinked`: $D_4$ symmetries of
  `petersenTwoModel`.
- `Papers.arxiv_2201_11505.isInducedPath_single`, `Papers.arxiv_2201_11505.isInducedPath_cons`,
  `Papers.arxiv_2201_11505.interiorVerts_cons`,
  `Papers.arxiv_2201_11505.IsPentagraph.false_of_two_induced_paths`,
  `Papers.arxiv_2201_11505.exists_model_induced_path`: induced-path lifting and opposite-parity
  long-odd-hole contradictions.
- `Papers.arxiv_2201_11505.IsHandle13`, `Papers.arxiv_2201_11505.handleX`,
  `Papers.arxiv_2201_11505.handleY`: $1$-$3$ handles and their neighbor sets $X, Y$.
- `Papers.arxiv_2201_11505.petersenTwo_handle_contradiction`: rules out the post-Step-(3) handle
  and attachment configuration in a finite pentagraph with no strong parity star-cutset.

## Formalization Notes

See `README.md#formalization-notes` (none in this module; two vertices in $X$ sharing a
common neighbor $y \in Y$ are joined by the even length-$2$ induced path $x\text{-}y\text{-}x'$
with interior $\{y\}$ in the strong parity star-cutset component).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Induced-Path Extension, Model Symmetries, and Path Lifting -/

section WalkAndModelHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Every single-edge walk is an induced path. -/
lemma isInducedPath_single {u v : V} (h : G.Adj u v) :
    IsInducedPath (Walk.cons h Walk.nil) := by
  rw [isInducedPath_iff]
  refine ⟨by simp [h.ne], Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd hadj (G.loopless.irrefl _) | simp

/-- Prepending a vertex `u` adjacent to `a` and nonadjacent to all other vertices of an induced
path `Q : G.Walk a b` produces an induced path `Walk.cons hua Q`. -/
lemma isInducedPath_cons {u a b : V} {Q : G.Walk a b} (hQ : IsInducedPath Q)
    (hua : G.Adj u a) (hu_not : u ∉ Q.support)
    (hu_nadj : ∀ z ∈ Q.support, z ≠ a → ¬ G.Adj u z) :
    IsInducedPath (Walk.cons hua Q) := by
  rw [isInducedPath_iff] at hQ ⊢
  refine ⟨Walk.IsPath.cons hQ.1 hu_not,
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hx hy
  rw [Walk.edges_cons, List.mem_cons]
  rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
  · exact absurd hadj (G.loopless.irrefl _)
  · by_cases hya : y = a
    · subst hya; exact Or.inl rfl
    · exact absurd hadj (hu_nadj y hy' hya)
  · by_cases hxa : x = a
    · subst hxa; exact Or.inl Sym2.eq_swap
    · exact absurd hadj.symm (hu_nadj x hx' hxa)
  · exact Or.inr (hQ.2.mem_edges hx' hy' hadj)

/-- Prepending one edge to a non-nil walk inserts the old start vertex into `interiorVerts`. -/
lemma interiorVerts_cons {u a b : V} (hua : G.Adj u a) {Q : G.Walk a b} (hlen : 1 ≤ Q.length) :
    interiorVerts (Walk.cons hua Q) = insert a (interiorVerts Q) := by
  cases Q with
  | nil => simp at hlen
  | cons h r =>
    ext z
    simp [mem_interiorVerts_iff, Walk.support_cons,
      List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]

/-- In a pentagraph, an induced path `R` cannot be internally anticomplete to two induced paths
`Q₁, Q₂` with the same endpoints whose lengths have opposite parity and satisfy
`6 ≤ R.length + Qᵢ.length`. -/
lemma IsPentagraph.false_of_two_induced_paths (hG : IsPentagraph G) {a b : V}
    {R Q₁ Q₂ : G.Walk a b} (hR : IsInducedPath R) (hQ₁ : IsInducedPath Q₁)
    (hQ₂ : IsInducedPath Q₂) (hR2 : 2 ≤ R.length) (hQ₁2 : 2 ≤ Q₁.length)
    (hQ₂2 : 2 ≤ Q₂.length) (h6₁ : 6 ≤ R.length + Q₁.length) (h6₂ : 6 ≤ R.length + Q₂.length)
    (hpar : Q₁.length % 2 ≠ Q₂.length % 2)
    (hanti₁ : IsAnticomplete G (interiorVerts R) (interiorVerts Q₁))
    (hanti₂ : IsAnticomplete G (interiorVerts R) (interiorVerts Q₂)) : False := by
  have hev₁ := hG.even_length_add_of_isInducedPath hR hQ₁ hR2 hQ₁2 h6₁ hanti₁
  have hev₂ := hG.even_length_add_of_isInducedPath hR hQ₂ hR2 hQ₂2 h6₂ hanti₂
  rw [Nat.even_iff] at hev₁ hev₂
  omega

private def rotStep : Fin 4 → Fin 8
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6

/-- Rotation automorphism of `petersenTwoModel` shifting `i ↦ i + 2 * k`. -/
def petersenTwoModelRot (k : Fin 4) : petersenTwoModel ≃g petersenTwoModel where
  toFun i := i + rotStep k
  invFun i := i - rotStep k
  left_inv i := by fin_cases k <;> fin_cases i <;> rfl
  right_inv i := by fin_cases k <;> fin_cases i <;> rfl
  map_rel_iff' := by
    have h : ∀ (m : Fin 4) (i j : Fin 8),
        petersenTwoModel.Adj (i + rotStep m) (j + rotStep m) ↔
          petersenTwoModel.Adj i j := by decide
    exact h k

@[simp]
lemma petersenTwoModelRot_apply (k : Fin 4) (i : Fin 8) :
    petersenTwoModelRot k i = i + match k with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 := by
  fin_cases k <;> rfl

/-- Reflection automorphism of `petersenTwoModel` fixing `1` and `5` and swapping `0 ↔ 2`,
`3 ↔ 7`, `4 ↔ 6`. -/
def petersenTwoModelRefl02 : petersenTwoModel ≃g petersenTwoModel where
  toFun i := 2 - i
  invFun i := 2 - i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    have h : ∀ i j : Fin 8, petersenTwoModel.Adj (2 - i) (2 - j) ↔
        petersenTwoModel.Adj i j := by decide
    exact h

@[simp]
lemma petersenTwoModelRefl02_apply (i : Fin 8) : petersenTwoModelRefl02 i = 2 - i := by rfl

/-- Every non-linked nonadjacent pair `(u, v)` in `petersenTwoModel` is the image of `(0, 2)`
under an automorphism of `petersenTwoModel`. -/
lemma exists_petersenTwoModel_iso_of_not_isLinked {u v : Fin 8} (hne : u ≠ v)
    (hnadj : ¬ petersenTwoModel.Adj u v) (hnlink : ¬ IsLinked petersenTwoModel u v) :
    ∃ σ : petersenTwoModel ≃g petersenTwoModel, σ 0 = u ∧ σ 2 = v := by
  rw [not_isLinked_petersenTwo_iff hne hnadj] at hnlink
  rcases hnlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨petersenTwoModelRot 0, rfl, rfl⟩
  · exact ⟨petersenTwoModelRefl02, rfl, rfl⟩
  · exact ⟨petersenTwoModelRot 1, rfl, rfl⟩
  · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 1), rfl, rfl⟩
  · exact ⟨petersenTwoModelRot 2, rfl, rfl⟩
  · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 2), rfl, rfl⟩
  · exact ⟨petersenTwoModelRot 3, rfl, rfl⟩
  · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 3), rfl, rfl⟩

/-- Decidable check that `u :: l` is a walk ending at `v` in `petersenTwoModel`. -/
@[expose] def p2WalkBool : Fin 8 → List (Fin 8) → Fin 8 → Bool
  | u, [], v => decide (u = v)
  | u, x :: xs, v => decide (petersenTwoModel.Adj u x) && p2WalkBool x xs v

/-- Decidable check that a list of vertices in `Fin 8` has no duplicates. -/
@[expose] def p2NodupBool : List (Fin 8) → Bool
  | [] => true
  | x :: xs => !xs.contains x && p2NodupBool xs

/-- Decidable check that a walk `u :: l` in `petersenTwoModel` is chordless. -/
@[expose] def p2ChordlessBool : Fin 8 → List (Fin 8) → Bool
  | _, [] => true
  | u, a :: rest =>
      rest.all (fun y ↦ !decide (petersenTwoModel.Adj u y)) && p2ChordlessBool a rest

/-- Combined Boolean predicate certifying that `a :: tail` is an induced path from `a` to `b`
in `petersenTwoModel`. -/
@[expose] def isModelInducedPath (a : Fin 8) (tail : List (Fin 8)) (b : Fin 8) : Bool :=
  p2WalkBool a tail b && p2NodupBool (a :: tail) && p2ChordlessBool a tail

private def p2WalkOfTail : ∀ (u : Fin 8) (l : List (Fin 8)) (v : Fin 8),
    p2WalkBool u l v = true → petersenTwoModel.Walk u v
  | u, [], v, h =>
    have heq : u = v := of_decide_eq_true (by simpa [p2WalkBool] using h)
    heq ▸ .nil
  | u, x :: xs, v, h =>
    have h' : petersenTwoModel.Adj u x ∧ p2WalkBool x xs v = true := by
      simpa [p2WalkBool] using h
    .cons h'.1 (p2WalkOfTail x xs v h'.2)

private lemma p2WalkOfTail_support (u : Fin 8) (l : List (Fin 8)) (v : Fin 8)
    (h : p2WalkBool u l v = true) : (p2WalkOfTail u l v h).support = u :: l := by
  induction l generalizing u with
  | nil => rcases of_decide_eq_true (by simpa [p2WalkBool] using h) with rfl; rfl
  | cons x _ ih => simp only [p2WalkOfTail, Walk.support_cons, ih x]

private lemma p2WalkOfTail_length (u : Fin 8) (l : List (Fin 8)) (v : Fin 8)
    (h : p2WalkBool u l v = true) : (p2WalkOfTail u l v h).length = l.length := by
  induction l generalizing u with
  | nil => rcases of_decide_eq_true (by simpa [p2WalkBool] using h) with rfl; rfl
  | cons x _ ih => simp only [p2WalkOfTail, Walk.length_cons, List.length_cons, ih x]

private lemma p2Nodup_of_bool {l : List (Fin 8)} (h : p2NodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [p2NodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private lemma p2Chordless_of_bool (u : Fin 8) (l : List (Fin 8)) (v : Fin 8)
    (hw : p2WalkBool u l v = true) (hnc : p2ChordlessBool u l = true) :
    (p2WalkOfTail u l v hw).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  induction l generalizing u with
  | nil =>
    rcases of_decide_eq_true (by simpa [p2WalkBool] using hw) with rfl
    intro a b ha hb hadj
    simp only [p2WalkOfTail, Walk.support_nil, List.mem_singleton] at ha hb
    subst ha hb; exact absurd hadj (petersenTwoModel.loopless.irrefl _)
  | cons x xs ih =>
    simp only [p2ChordlessBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hnc
    have hw' : petersenTwoModel.Adj u x ∧ p2WalkBool x xs v = true := by
      simpa [p2WalkBool] using hw
    intro a b ha hb hadj
    rw [p2WalkOfTail_support] at ha hb
    simp only [p2WalkOfTail, Walk.edges_cons, List.mem_cons]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd hadj (petersenTwoModel.loopless.irrefl _)
    · rcases List.mem_cons.mp hb' with rfl | hb'' <;>
        [exact Or.inl rfl; exact absurd hadj (hnc.1 b hb'')]
    · rcases List.mem_cons.mp ha' with rfl | ha'' <;>
        [exact Or.inl Sym2.eq_swap; exact absurd hadj.symm (hnc.1 a ha'')]
    · exact Or.inr (ih x hw'.2 hnc.2 (by rwa [p2WalkOfTail_support])
        (by rwa [p2WalkOfTail_support]) hadj)

private lemma mem_dropLast_decide (P : Fin 8 → Prop) [DecidablePred P] {l : List (Fin 8)}
    {i : Fin 8} (hi : i ∈ l.dropLast) (h : l.dropLast.all (fun k ↦ decide (P k)) = true) :
    P i :=
  of_decide_eq_true (List.all_eq_true.mp h i hi)

/-- Lift a certified induced path `a :: tail` in `petersenTwoModel` along `g` to an induced path
in `G` with explicit length, support, and internal vertices. -/
lemma exists_model_induced_path (g : petersenTwoModel ↪g G) {a b : Fin 8} {tail : List (Fin 8)}
    (h : isModelInducedPath a tail b = true) :
    ∃ Q : G.Walk (g a) (g b), IsInducedPath Q ∧ Q.length = tail.length ∧
      (∀ z ∈ Q.support, ∃ i ∈ a :: tail, z = g i) ∧
      (∀ z ∈ interiorVerts Q, ∃ i ∈ tail.dropLast, z = g i) := by
  simp only [isModelInducedPath, Bool.and_eq_true] at h
  rcases h with ⟨⟨hw, hnd⟩, hnc⟩
  let w := p2WalkOfTail a tail b hw
  have hw_ind : IsInducedPath w := isInducedPath_iff.mpr
    ⟨Walk.IsPath.mk' (by rw [p2WalkOfTail_support]; exact p2Nodup_of_bool hnd),
     p2Chordless_of_bool a tail b hw hnc⟩
  refine ⟨w.map g.toHom, isInducedPath_map_embedding g hw_ind,
    by rw [Walk.length_map, p2WalkOfTail_length], ?_, ?_⟩
  · intro z hz
    rw [Walk.support_map, p2WalkOfTail_support, List.mem_map] at hz
    rcases hz with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · intro z hz
    rw [mem_interiorVerts_iff, Walk.support_map, p2WalkOfTail_support, List.map_cons,
      List.tail_cons, ← List.map_dropLast, List.mem_map] at hz
    rcases hz with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Extend a certified model induced path starting at `g 0` on the left by `y ∉ Set.range g` whose
unique neighbor in `Set.range g` is `g 0`. -/
private lemma exists_y_model_path (g : petersenTwoModel ↪g G) {y : V} (hy : y ∉ Set.range g)
    (hy0 : G.Adj y (g 0)) (hy_only : ∀ i : Fin 8, i ≠ 0 → ¬ G.Adj y (g i))
    {b : Fin 8} {tail : List (Fin 8)} (h : isModelInducedPath 0 tail b = true)
    (ht : 1 ≤ tail.length) :
    ∃ Q : G.Walk y (g b), IsInducedPath Q ∧ Q.length = tail.length + 1 ∧
      (∀ z ∈ Q.support, z = y ∨ ∃ i ∈ 0 :: tail, z = g i) ∧
      (∀ z ∈ interiorVerts Q, z = g 0 ∨ ∃ i ∈ tail.dropLast, z = g i) := by
  obtain ⟨Q₀, hQ₀, hlen₀, hsupp₀, hint₀⟩ := exists_model_induced_path g h
  have hy_not : y ∉ Q₀.support := fun hmem ↦ by
    obtain ⟨i, _, hi⟩ := hsupp₀ y hmem; exact hy ⟨i, hi.symm⟩
  have hy_nadj : ∀ z ∈ Q₀.support, z ≠ g 0 → ¬ G.Adj y z := fun z hz hne ↦ by
    obtain ⟨i, _, rfl⟩ := hsupp₀ z hz
    exact hy_only i (fun hi ↦ hne (congrArg g hi))
  refine ⟨Walk.cons hy0 Q₀, isInducedPath_cons hQ₀ hy0 hy_not hy_nadj,
    by rw [Walk.length_cons, hlen₀], ?_, ?_⟩
  · intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim Or.inl (fun h' ↦ Or.inr (hsupp₀ z h'))
  · intro z hz
    rw [interiorVerts_cons hy0 (by omega : 1 ≤ Q₀.length), Set.mem_insert_iff] at hz
    exact hz.elim Or.inl (fun h' ↦ Or.inr (hint₀ z h'))

/-- Extend a certified model induced path starting at `g 0` avoiding `2` on the left by `x - y`
from a $1$-$3$ handle `g 0 - y - x - g 2`. -/
private lemma exists_xy_model_path (g : petersenTwoModel ↪g G) {x y : V}
    (hx : x ∉ Set.range g) (hy : y ∉ Set.range g) (hxy : G.Adj x y) (hy0 : G.Adj y (g 0))
    (hx_only : ∀ i : Fin 8, i ≠ 2 → ¬ G.Adj x (g i))
    (hy_only : ∀ i : Fin 8, i ≠ 0 → ¬ G.Adj y (g i))
    {b : Fin 8} {tail : List (Fin 8)} (h : isModelInducedPath 0 tail b = true)
    (ht : 1 ≤ tail.length) (h2 : (2 : Fin 8) ∉ (0 :: tail)) :
    ∃ Q : G.Walk x (g b), IsInducedPath Q ∧ Q.length = tail.length + 2 ∧
      (∀ z ∈ interiorVerts Q, z = y ∨ z = g 0 ∨ ∃ i ∈ tail.dropLast, z = g i) := by
  obtain ⟨Q₁, hQ₁, hlen₁, hsupp₁, hint₁⟩ := exists_y_model_path g hy hy0 hy_only h ht
  have hx_not : x ∉ Q₁.support := fun hmem ↦ by
    rcases hsupp₁ x hmem with rfl | ⟨i, _, hi⟩
    · exact hxy.ne rfl
    · exact hx ⟨i, hi.symm⟩
  have hx_nadj : ∀ z ∈ Q₁.support, z ≠ y → ¬ G.Adj x z := fun z hz hne ↦ by
    rcases hsupp₁ z hz with rfl | ⟨i, hi, rfl⟩
    · exact absurd rfl hne
    · exact hx_only i (fun h2i ↦ h2 (h2i ▸ hi))
  refine ⟨Walk.cons hxy Q₁, isInducedPath_cons hQ₁ hxy hx_not hx_nadj,
    by rw [Walk.length_cons, hlen₁], ?_⟩
  intro z hz
  rw [interiorVerts_cons hxy (by omega : 1 ≤ Q₁.length), Set.mem_insert_iff] at hz
  exact hz.elim Or.inl (fun h' ↦ Or.inr (hint₁ z h'))

end WalkAndModelHelpers

/-! ### 2. $1$-$3$ Handles, Sets $X, Y$, and Strong Parity Star-Cutset -/

section HandlesAndCutset

variable {V : Type*} {G : SimpleGraph V}

/-- A *$1$-$3$ handle* over an embedded copy `g : petersenTwoModel ↪g G` (with vertices `g 0 .. g 7`
matching `1..8` of `fig:Petersen-1`) is an induced path `R` of length $3$ between `g 0` and `g 2`
whose interior is disjoint from `Set.range g` and has no neighbors in `Set.range g \ {g 0, g 2}`. -/
def IsHandle13 (g : petersenTwoModel ↪g G) (R : G.Walk (g 0) (g 2)) : Prop :=
  IsInducedPath R ∧ R.length = 3 ∧ interiorVerts R ⊆ (Set.range g)ᶜ ∧
    ∀ i : Fin 8, i ≠ 0 → i ≠ 2 → ∀ z ∈ interiorVerts R, ¬ G.Adj (g i) z

@[simp]
lemma isHandle13_iff {g : petersenTwoModel ↪g G} {R : G.Walk (g 0) (g 2)} :
    IsHandle13 g R ↔ IsInducedPath R ∧ R.length = 3 ∧ interiorVerts R ⊆ (Set.range g)ᶜ ∧
      ∀ i : Fin 8, i ≠ 0 → i ≠ 2 → ∀ z ∈ interiorVerts R, ¬ G.Adj (g i) z := by rfl

/-- The set $X$ of neighbors of `g 2` (vertex $3$) lying in the interior of some $1$-$3$ handle. -/
def handleX (g : petersenTwoModel ↪g G) : Set V :=
  {x : V | ∃ R : G.Walk (g 0) (g 2), IsHandle13 g R ∧ x ∈ interiorVerts R ∧ G.Adj x (g 2)}

@[simp]
lemma mem_handleX_def {g : petersenTwoModel ↪g G} {x : V} :
    x ∈ handleX g ↔ ∃ R : G.Walk (g 0) (g 2),
      IsHandle13 g R ∧ x ∈ interiorVerts R ∧ G.Adj x (g 2) := by rfl

/-- The set $Y$ of neighbors of `g 0` (vertex $1$) lying in the interior of some $1$-$3$ handle. -/
def handleY (g : petersenTwoModel ↪g G) : Set V :=
  {y : V | ∃ R : G.Walk (g 0) (g 2), IsHandle13 g R ∧ y ∈ interiorVerts R ∧ G.Adj (g 0) y}

@[simp]
lemma mem_handleY_def {g : petersenTwoModel ↪g G} {y : V} :
    y ∈ handleY g ↔ ∃ R : G.Walk (g 0) (g 2),
      IsHandle13 g R ∧ y ∈ interiorVerts R ∧ G.Adj (g 0) y := by rfl

private lemma exists_handle13_of_verts (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x y : V} (hx : x ∉ Set.range g) (hy : y ∉ Set.range g)
    (h0y : G.Adj (g 0) y) (hyx : G.Adj y x) (hx2 : G.Adj x (g 2)) :
    ∃ R : G.Walk (g 0) (g 2), IsHandle13 g R ∧ interiorVerts R = {y, x} := by
  have h02 : ¬ G.Adj (g 0) (g 2) := fun h ↦
    (by decide : ¬ petersenTwoModel.Adj 0 2) (g.map_adj_iff.mp h)
  have h0x : ¬ G.Adj (g 0) x := fun h ↦
    (by decide : (0 : Fin 8) ≠ 2) (hdeg1 x hx 0 2 h.symm hx2)
  have hy2 : ¬ G.Adj y (g 2) := fun h ↦
    (by decide : (0 : Fin 8) ≠ 2) (hdeg1 y hy 0 2 h0y.symm h)
  have hR2 : IsInducedPath (Walk.cons hyx (Walk.cons hx2 Walk.nil)) :=
    isInducedPath_cons (isInducedPath_single hx2) hyx
      (by simp [hyx.ne, show y ≠ g 2 from fun h ↦ hy ⟨2, h.symm⟩])
      (fun z hz hzx ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl hzx
        · exact hy2)
  let R : G.Walk (g 0) (g 2) := Walk.cons h0y (Walk.cons hyx (Walk.cons hx2 Walk.nil))
  have hR : IsInducedPath R :=
    isInducedPath_cons hR2 h0y
      (by simp [h0y.ne, show g 0 ≠ x from fun h ↦ hx ⟨0, h⟩,
        show g 0 ≠ g 2 from g.injective.ne (by decide)])
      (fun z hz hzy ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact absurd rfl hzy
        · exact h0x
        · exact h02)
  have hRint : interiorVerts R = {y, x} := by ext z; simp [R, mem_interiorVerts_iff]
  refine ⟨R, ⟨hR, rfl, ?_, ?_⟩, hRint⟩
  · rw [hRint]; rintro z (rfl | rfl) <;> assumption
  · intro i hi0 hi2 z hz hiz
    rw [hRint] at hz
    rcases hz with rfl | rfl
    · exact hi0 (hdeg1 z hy i 0 hiz.symm h0y.symm)
    · exact hi2 (hdeg1 z hx i 2 hiz.symm hx2)

private lemma mem_handleX_iff (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x : V} :
    x ∈ handleX g ↔
      x ∉ Set.range g ∧ G.Adj x (g 2) ∧ ∃ y ∉ Set.range g, G.Adj (g 0) y ∧ G.Adj y x := by
  constructor
  · rintro ⟨R, ⟨hR, hlen, hsub, _⟩, hxint, hx2⟩
    obtain ⟨a, b, _, ha, hb, hint, h0a, hab, _⟩ :=
      interiorVerts_length_three (isInducedPath_iff.mp hR).1 hlen
    have hxb : x = b := by
      rw [hint] at hxint
      rcases hxint with rfl | rfl
      · exact absurd (hdeg1 x (hsub ha) 0 2 h0a.symm hx2) (by decide)
      · rfl
    subst hxb
    exact ⟨hsub hb, hx2, a, hsub ha, h0a, hab⟩
  · rintro ⟨hx, hx2, y, hy, h0y, hyx⟩
    obtain ⟨R, hR, hRint⟩ := exists_handle13_of_verts g hdeg1 hx hy h0y hyx hx2
    exact ⟨R, hR, by rw [hRint]; simp, hx2⟩

private lemma mem_handleY_iff (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {y : V} :
    y ∈ handleY g ↔
      y ∉ Set.range g ∧ G.Adj (g 0) y ∧ ∃ x ∉ Set.range g, G.Adj y x ∧ G.Adj x (g 2) := by
  constructor
  · rintro ⟨R, ⟨hR, hlen, hsub, _⟩, hyint, h0y⟩
    obtain ⟨a, b, _, ha, hb, hint, _, hab, hb2⟩ :=
      interiorVerts_length_three (isInducedPath_iff.mp hR).1 hlen
    have hya : y = a := by
      rw [hint] at hyint
      rcases hyint with rfl | rfl
      · rfl
      · exact absurd (hdeg1 y (hsub hb) 0 2 h0y.symm hb2) (by decide)
    subst hya
    exact ⟨hsub ha, h0y, b, hsub hb, hab, hb2⟩
  · rintro ⟨hy, h0y, x, hx, hyx, hx2⟩
    obtain ⟨R, hR, hRint⟩ := exists_handle13_of_verts g hdeg1 hx hy h0y hyx hx2
    exact ⟨R, hR, by rw [hRint]; simp, h0y⟩

private lemma exists_handleY_of_mem_handleX (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x : V} (hx : x ∈ handleX g) : ∃ y ∈ handleY g, G.Adj y x := by
  obtain ⟨hxV, hx2, y, hyV, h0y, hyx⟩ := (mem_handleX_iff g hdeg1).mp hx
  exact ⟨y, (mem_handleY_iff g hdeg1).mpr ⟨hyV, h0y, x, hxV, hyx, hx2⟩, hyx⟩

private lemma exists_handleX_of_mem_handleY (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {y : V} (hy : y ∈ handleY g) : ∃ x ∈ handleX g, G.Adj y x := by
  obtain ⟨hyV, h0y, x, hxV, hyx, hx2⟩ := (mem_handleY_iff g hdeg1).mp hy
  exact ⟨x, (mem_handleX_iff g hdeg1).mpr ⟨hxV, hx2, y, hyV, h0y, hyx⟩, hyx⟩

private lemma handleX_not_mem_range (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x : V} (hx : x ∈ handleX g) : x ∉ Set.range g :=
  ((mem_handleX_iff g hdeg1).mp hx).1

private lemma handleX_adj_two (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x : V} (hx : x ∈ handleX g) : G.Adj x (g 2) :=
  ((mem_handleX_iff g hdeg1).mp hx).2.1

private lemma handleX_not_adj_other (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x : V} (hx : x ∈ handleX g) {i : Fin 8} (hi : i ≠ 2) : ¬ G.Adj x (g i) := fun h ↦
  hi (hdeg1 x (handleX_not_mem_range g hdeg1 hx) i 2 h (handleX_adj_two g hdeg1 hx))

private lemma handleY_not_mem_range (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {y : V} (hy : y ∈ handleY g) : y ∉ Set.range g :=
  ((mem_handleY_iff g hdeg1).mp hy).1

private lemma handleY_adj_zero (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {y : V} (hy : y ∈ handleY g) : G.Adj (g 0) y :=
  ((mem_handleY_iff g hdeg1).mp hy).2.1

private lemma handleY_not_adj_other (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {y : V} (hy : y ∈ handleY g) {i : Fin 8} (hi : i ≠ 0) : ¬ G.Adj y (g i) := fun h ↦
  hi (hdeg1 y (handleY_not_mem_range g hdeg1 hy) i 0 h (handleY_adj_zero g hdeg1 hy).symm)

private lemma disjoint_handleX_handleY (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j) :
    Disjoint (handleX g) (handleY g) :=
  Set.disjoint_left.mpr fun z hzX hzY ↦
    (by decide : (0 : Fin 8) ≠ 2)
      (hdeg1 z (handleX_not_mem_range g hdeg1 hzX) 0 2
        (handleY_adj_zero g hdeg1 hzY).symm (handleX_adj_two g hdeg1 hzX))

/-- Every two distinct vertices of `K \ {g 2} = X ∪ {g 3}` are joined by an even-length induced
path with interior contained in `B = Y ∪ {g 0, g 1, g 4, g 5, g 6, g 7}`. -/
private lemma exists_even_path_handleK (hG : IsPentagraph G) (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ handleX g ∪ {g 3}) (hz₂ : z₂ ∈ handleX g ∪ {g 3}) (hne : z₁ ≠ z₂) :
    ∃ p : G.Walk z₁ z₂, IsInducedPath p ∧ Even p.length ∧
      interiorVerts p ⊆ handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7} := by
  have hx_to_3 : ∀ x ∈ handleX g,
      ∃ p : G.Walk x (g 3), IsInducedPath p ∧ p.length = 4 ∧
        interiorVerts p ⊆ handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7} := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_handleY_of_mem_handleX g hdeg1 hx
    obtain ⟨Q, hQ, hlen, hint⟩ := exists_xy_model_path g
      (handleX_not_mem_range g hdeg1 hx) (handleY_not_mem_range g hdeg1 hy)
      hyx.symm (handleY_adj_zero g hdeg1 hy).symm
      (fun i hi ↦ handleX_not_adj_other g hdeg1 hx hi)
      (fun i hi ↦ handleY_not_adj_other g hdeg1 hy hi)
      (by decide : isModelInducedPath 0 [7, 3] 3 = true) (by decide) (by decide)
    refine ⟨Q, hQ, hlen, fun z hz ↦ ?_⟩
    rcases hint z hz with rfl | rfl | ⟨i, hi, rfl⟩
    · exact Or.inl hy
    · exact Or.inr (by simp)
    · have hi7 : i = 7 := mem_dropLast_decide (fun k ↦ k = 7) hi (by decide)
      subst hi7; exact Or.inr (by simp)
  rcases hz₁ with hx₁ | rfl <;> rcases hz₂ with hx₂ | rfl
  · obtain ⟨y₁, hy₁, hy₁z₁⟩ := exists_handleY_of_mem_handleX g hdeg1 hx₁
    obtain ⟨y₂, hy₂, hy₂z₂⟩ := exists_handleY_of_mem_handleX g hdeg1 hx₂
    have hnzz : ¬ G.Adj z₁ z₂ :=
      hG.not_adj_of_commonNeighbor (handleX_adj_two g hdeg1 hx₁) (handleX_adj_two g hdeg1 hx₂).symm
    by_cases hy12 : y₁ = y₂
    · subst hy12
      let p : G.Walk z₁ z₂ := Walk.cons hy₁z₁.symm (Walk.cons hy₂z₂ Walk.nil)
      have hp : IsInducedPath p := isInducedPath_cons (isInducedPath_single hy₂z₂) hy₁z₁.symm
        (by simp [hy₁z₁.ne.symm, hne]) (fun z hz hzy ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact absurd rfl hzy
          · exact hnzz)
      refine ⟨p, hp, ⟨1, rfl⟩, fun z hz ↦ ?_⟩
      have : z = y₁ := by simpa [p, mem_interiorVerts_iff] using hz
      exact Or.inl (this ▸ hy₁)
    · have hnyy : ¬ G.Adj y₁ y₂ :=
        hG.not_adj_of_commonNeighbor (handleY_adj_zero g hdeg1 hy₁).symm
          (handleY_adj_zero g hdeg1 hy₂)
      have hnz1y2 : ¬ G.Adj z₁ y₂ := fun h ↦ hy12 <|
        hG.eq_of_two_commonNeighbors (fun heq ↦ handleX_not_mem_range g hdeg1 hx₁ ⟨0, heq.symm⟩)
          hy₁z₁ (handleY_adj_zero g hdeg1 hy₁).symm h.symm (handleY_adj_zero g hdeg1 hy₂).symm
      have hnz2y1 : ¬ G.Adj y₁ z₂ := fun h ↦ hy12 <|
        hG.eq_of_two_commonNeighbors (fun heq ↦ handleX_not_mem_range g hdeg1 hx₂ ⟨0, heq.symm⟩)
          h (handleY_adj_zero g hdeg1 hy₁).symm hy₂z₂ (handleY_adj_zero g hdeg1 hy₂).symm
      have hz1_0 : ¬ G.Adj z₁ (g 0) := handleX_not_adj_other g hdeg1 hx₁ (by decide)
      have hz2_0 : ¬ G.Adj (g 0) z₂ := fun h ↦
        handleX_not_adj_other g hdeg1 hx₂ (by decide) h.symm
      have h2 := isInducedPath_cons (isInducedPath_single hy₂z₂) (handleY_adj_zero g hdeg1 hy₂)
        (by simp [(handleY_adj_zero g hdeg1 hy₂).ne,
          show g 0 ≠ z₂ from fun h ↦ handleX_not_mem_range g hdeg1 hx₂ ⟨0, h⟩])
        (fun z hz hzy ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact absurd rfl hzy
          · exact hz2_0)
      have h3 := isInducedPath_cons h2 (handleY_adj_zero g hdeg1 hy₁).symm
        (by simp [(handleY_adj_zero g hdeg1 hy₁).ne.symm, hy12,
          show y₁ ≠ z₂ from fun h ↦ Set.disjoint_left.mp (disjoint_handleX_handleY g hdeg1)
            (h ▸ hx₂) hy₁])
        (fun z hz hz0 ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl hz0
          · exact hnyy
          · exact hnz2y1)
      let p : G.Walk z₁ z₂ := Walk.cons hy₁z₁.symm
        (Walk.cons (handleY_adj_zero g hdeg1 hy₁).symm
          (Walk.cons (handleY_adj_zero g hdeg1 hy₂) (Walk.cons hy₂z₂ Walk.nil)))
      have hp : IsInducedPath p := isInducedPath_cons h3 hy₁z₁.symm
        (by simp [hy₁z₁.ne.symm,
          show z₁ ≠ g 0 from fun h ↦ handleX_not_mem_range g hdeg1 hx₁ ⟨0, h.symm⟩,
          show z₁ ≠ y₂ from fun h ↦ Set.disjoint_left.mp (disjoint_handleX_handleY g hdeg1)
            hx₁ (h ▸ hy₂), hne])
        (fun z hz hzy ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd rfl hzy
          · exact hz1_0
          · exact hnz1y2
          · exact hnzz)
      refine ⟨p, hp, ⟨2, rfl⟩, fun z hz ↦ ?_⟩
      have : z = y₁ ∨ z = g 0 ∨ z = y₂ := by simpa [p, mem_interiorVerts_iff] using hz
      rcases this with rfl | rfl | rfl
      · exact Or.inl hy₁
      · exact Or.inr (by simp)
      · exact Or.inl hy₂
  · obtain ⟨p, hp, hlen, hint⟩ := hx_to_3 z₁ hx₁
    exact ⟨p, hp, by rw [hlen]; exact ⟨2, rfl⟩, hint⟩
  · obtain ⟨p, hp, hlen, hint⟩ := hx_to_3 z₂ hx₂
    exact ⟨p.reverse, (isInducedPath_reverse p).mpr hp,
      by rw [Walk.length_reverse, hlen]; exact ⟨2, rfl⟩, by simpa using hint⟩
  · exact absurd rfl hne

/-- The set `B = Y ∪ {g 0, g 1, g 4, g 5, g 6, g 7}` is disjoint from `K = X ∪ {g 2, g 3}` and
lies inside a single connected component of `G.induce Kᶜ`. -/
private lemma handleB_connected_in_compl (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j) :
    let K : Set V := handleX g ∪ {g 2, g 3}
    let B : Set V := handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7}
    ∀ b ∈ B, ∃ hb : b ∈ Kᶜ,
      (G.induce Kᶜ).Reachable ⟨g 0, fun h ↦ by
        rcases h with hx | h23
        · exact handleX_not_mem_range g hdeg1 hx ⟨0, rfl⟩
        · rcases h23 with h2 | h3
          · exact (by decide : (0 : Fin 8) ≠ 2) (g.injective h2)
          · exact (by decide : (0 : Fin 8) ≠ 3) (g.injective h3)⟩ ⟨b, hb⟩ := by
  intro K B
  have hmemK : ∀ b ∈ B, b ∈ Kᶜ := fun b hb hbK ↦ by
    rcases hb with hy | hH
    · rcases hbK with hx | h23
      · exact Set.disjoint_left.mp (disjoint_handleX_handleY g hdeg1) hx hy
      · rcases h23 with rfl | rfl <;> exact handleY_not_mem_range g hdeg1 hy ⟨_, rfl⟩
    · rcases hbK with hx | h23
      · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact handleX_not_mem_range g hdeg1 hx ⟨_, rfl⟩
      · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h23 with h | h <;>
          exact absurd (g.injective h) (by decide)
  have h0K : g 0 ∈ Kᶜ := hmemK (g 0) (Or.inr (by simp))
  have h1K : g 1 ∈ Kᶜ := hmemK (g 1) (Or.inr (by simp))
  have h4K : g 4 ∈ Kᶜ := hmemK (g 4) (Or.inr (by simp))
  have h5K : g 5 ∈ Kᶜ := hmemK (g 5) (Or.inr (by simp))
  have h6K : g 6 ∈ Kᶜ := hmemK (g 6) (Or.inr (by simp))
  have h7K : g 7 ∈ Kᶜ := hmemK (g 7) (Or.inr (by simp))
  have hadj : ∀ i j : Fin 8, petersenTwoModel.Adj i j → G.Adj (g i) (g j) :=
    fun i j h ↦ g.map_adj_iff.mpr h
  have r01 : (G.induce Kᶜ).Reachable ⟨g 0, h0K⟩ ⟨g 1, h1K⟩ :=
    SimpleGraph.Adj.reachable (hadj 0 1 (by decide))
  have r15 : (G.induce Kᶜ).Reachable ⟨g 1, h1K⟩ ⟨g 5, h5K⟩ :=
    SimpleGraph.Adj.reachable (hadj 1 5 (by decide))
  have r54 : (G.induce Kᶜ).Reachable ⟨g 5, h5K⟩ ⟨g 4, h4K⟩ :=
    SimpleGraph.Adj.reachable (hadj 5 4 (by decide))
  have r56 : (G.induce Kᶜ).Reachable ⟨g 5, h5K⟩ ⟨g 6, h6K⟩ :=
    SimpleGraph.Adj.reachable (hadj 5 6 (by decide))
  have r07 : (G.induce Kᶜ).Reachable ⟨g 0, h0K⟩ ⟨g 7, h7K⟩ :=
    SimpleGraph.Adj.reachable (hadj 0 7 (by decide))
  intro b hb
  refine ⟨hmemK b hb, ?_⟩
  rcases hb with hy | hH
  · exact SimpleGraph.Adj.reachable (handleY_adj_zero g hdeg1 hy)
  · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.refl _
    · exact r01
    · exact (r01.trans r15).trans r54
    · exact r01.trans r15
    · exact (r01.trans r15).trans r56
    · exact r07

/-- If `D` is a nonempty subset of `Kᶜ` disjoint from `B` with no edges to `Kᶜ \ D`, then
`K = X ∪ {g 2, g 3}` is a strong parity star-cutset of `G`. -/
private lemma isStrongParityStarCutset_handleK_of_closed (hG : IsPentagraph G)
    (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {D : Set V} (hDne : D.Nonempty) (hDK : Disjoint D (handleX g ∪ {g 2, g 3}))
    (hDB : Disjoint D (handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7}))
    (hclosed : ∀ d ∈ D, ∀ v : V, G.Adj d v → v ∈ D ∨ v ∈ handleX g ∪ {g 2, g 3}) :
    HasStrongParityStarCutset G := by
  let K : Set V := handleX g ∪ {g 2, g 3}
  let B : Set V := handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7}
  have hBconn := handleB_connected_in_compl g hdeg1
  obtain ⟨h0K, _⟩ := hBconn (g 0) (Or.inr (by simp))
  obtain ⟨d₀, hd₀⟩ := hDne
  have hd₀K : d₀ ∈ Kᶜ := Set.disjoint_left.mp hDK hd₀
  have hdisc : ¬ (G.induce Kᶜ).Preconnected := by
    intro hpre
    obtain ⟨w⟩ := hpre ⟨d₀, hd₀K⟩ ⟨g 0, h0K⟩
    have hstay : ∀ {a b : (Kᶜ : Set V)} (p : (G.induce Kᶜ).Walk a b), a.1 ∈ D → b.1 ∈ D := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih =>
        apply ih
        exact (hclosed x.1 ha y.1 hxy).resolve_right y.2
    exact Set.disjoint_left.mp hDB (hstay w hd₀) (Or.inr (by simp))
  let A : (G.induce Kᶜ).ConnectedComponent := (G.induce Kᶜ).connectedComponentMk ⟨g 0, h0K⟩
  have hBsubA : B ⊆ Subtype.val '' A.supp := by
    intro b hb
    obtain ⟨hbK, hreach⟩ := hBconn b hb
    exact ⟨⟨b, hbK⟩, ConnectedComponent.sound hreach.symm, rfl⟩
  rw [hasStrongParityStarCutset_iff]
  refine ⟨K, isStrongParityStarCutset_iff.mpr ⟨hdisc, g 2, Or.inr (Or.inl rfl), ?_, A, ?_, ?_⟩⟩
  · intro y hy hne
    rcases hy with hx | (rfl | rfl)
    · exact (handleX_adj_two g hdeg1 hx).symm
    · exact absurd rfl hne
    · exact g.map_adj_iff.mpr (by decide : petersenTwoModel.Adj 2 3)
  · exact ⟨g 1, hBsubA (Or.inr (by simp)), g.map_adj_iff.mpr (by decide : petersenTwoModel.Adj 2 1)⟩
  · intro y hy z hz hne
    have hKdiff : K \ {g 2} ⊆ handleX g ∪ {g 3} := by
      rintro w ⟨hwX | (rfl | rfl), hne2⟩
      · exact Or.inl hwX
      · exact absurd rfl hne2
      · exact Or.inr rfl
    obtain ⟨p, hp, hev, hint⟩ := exists_even_path_handleK hG g hdeg1 (hKdiff hy) (hKdiff hz) hne
    exact ⟨p, hp, hev, hint.trans hBsubA⟩

end HandlesAndCutset

/-! ### 3. Step (4) Unique Neighbor and Final 9-Case Contradiction -/

section Step4AndElimination

variable {V : Type*} {G : SimpleGraph V}

/-- **Step (4)** (`arXiv:2201.11505`, lines 691–702): a vertex `v ∉ Set.range g` has at most one
neighbor in `B = Y ∪ {g 0, g 1, g 4, g 5, g 6, g 7}`. -/
private lemma unique_neighbor_in_B (hG : IsPentagraph G) (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {v : V} (hv : v ∉ Set.range g)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7})
    (hu₂ : u₂ ∈ handleY g ∪ {g 0, g 1, g 4, g 5, g 6, g 7})
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) : u₁ = u₂ := by
  by_contra hne
  have hy_vs_H : ∀ {y : V} {i : Fin 8}, y ∈ handleY g → i ∈ ({0, 1, 4, 5, 6, 7} : Set (Fin 8)) →
      G.Adj v y → G.Adj v (g i) → False := by
    intro y i hy hi hvy hvi
    have hyV := handleY_not_mem_range g hdeg1 hy
    have h0y := handleY_adj_zero g hdeg1 hy
    have hv_other : ∀ j : Fin 8, j ≠ i → ¬ G.Adj v (g j) := fun j hj h ↦ hj (hdeg1 v hv j i h hvi)
    have hlen5_false : ∀ (Q : G.Walk y (g i)), IsInducedPath Q → Q.length = 5 →
        (∀ z ∈ interiorVerts Q, z ≠ v ∧ ¬ G.Adj v z) → False := by
      intro Q hQ hQ5 hno
      have hyi_ne : y ≠ g i := fun h ↦ hyV ⟨i, h.symm⟩
      have hyi_nadj : ¬ G.Adj y (g i) := hG.not_adj_of_commonNeighbor hvy.symm hvi
      let P2 : G.Walk y (g i) := Walk.cons hvy.symm (Walk.cons hvi Walk.nil)
      have hP2 : IsInducedPath P2 := isInducedPath_cons (isInducedPath_single hvi) hvy.symm
        (by simp [hvy.ne.symm, hyi_ne]) (fun z hz hzv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact absurd rfl hzv
          · exact hyi_nadj)
      have hanti : IsAnticomplete G (interiorVerts P2) (interiorVerts Q) := by
        rw [isAnticomplete_iff]
        have hP2int : interiorVerts P2 = {v} := by ext z; simp [P2, mem_interiorVerts_iff]
        rw [hP2int]
        exact ⟨Set.disjoint_left.mpr fun z hz hzQ ↦ (hno z hzQ).1 (Set.mem_singleton_iff.mp hz),
          fun z hz w hw hadj ↦ (hno w hw).2 ((Set.mem_singleton_iff.mp hz) ▸ hadj)⟩
      have hev := hG.even_length_add_of_isInducedPath hP2 hQ (by simp [P2]) (by omega)
        (by simp [P2, hQ5]) hanti
      rw [show P2.length = 2 from rfl, hQ5] at hev
      exact (by decide : ¬ Even (2 + 5)) hev
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hG.not_adj_of_commonNeighbor hvy.symm hvi h0y.symm
    · exact hv ⟨0, (hG.eq_of_two_commonNeighbors (fun h ↦ hyV ⟨1, h.symm⟩)
        hvy hvi h0y (g.map_adj_iff.mpr (by decide : petersenTwoModel.Adj 0 1))).symm⟩
    · obtain ⟨Q, hQ, hlen, _, hint⟩ := exists_y_model_path g hyV h0y.symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 hy hj)
        (by decide : isModelInducedPath 0 [7, 6, 5, 4] 4 = true) (by decide)
      refine hlen5_false Q hQ hlen fun z hz ↦ ?_
      rcases hint z hz with rfl | ⟨j, hj, rfl⟩
      · exact ⟨fun h ↦ hv ⟨0, h⟩, hv_other 0 (by decide)⟩
      · exact ⟨fun h ↦ hv ⟨j, h⟩, hv_other j (mem_dropLast_decide (fun k ↦ k ≠ 4) hj (by decide))⟩
    · obtain ⟨Q, hQ, hlen, _, hint⟩ := exists_y_model_path g hyV h0y.symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 hy hj)
        (by decide : isModelInducedPath 0 [7, 3, 4, 5] 5 = true) (by decide)
      refine hlen5_false Q hQ hlen fun z hz ↦ ?_
      rcases hint z hz with rfl | ⟨j, hj, rfl⟩
      · exact ⟨fun h ↦ hv ⟨0, h⟩, hv_other 0 (by decide)⟩
      · exact ⟨fun h ↦ hv ⟨j, h⟩, hv_other j (mem_dropLast_decide (fun k ↦ k ≠ 5) hj (by decide))⟩
    · obtain ⟨x, hx, hyx⟩ := exists_handleX_of_mem_handleY g hdeg1 hy
      have hxV := handleX_not_mem_range g hdeg1 hx
      obtain ⟨Q₀, hQ₀, hlen₀, hsupp₀, hint₀⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 2 [3, 7, 6] 6 = true)
      have hlen₀' : Q₀.length = 3 := hlen₀
      have hx_not : x ∉ Q₀.support := fun hm ↦ by
        obtain ⟨j, _, rfl⟩ := hsupp₀ x hm; exact hxV ⟨j, rfl⟩
      have hx_nadj : ∀ z ∈ Q₀.support, z ≠ g 2 → ¬ G.Adj x z := fun z hz hz2 ↦ by
        obtain ⟨j, _, rfl⟩ := hsupp₀ z hz
        exact handleX_not_adj_other g hdeg1 hx fun hj ↦ hz2 (congrArg g hj)
      let Q₁ : G.Walk x (g 6) := Walk.cons (handleX_adj_two g hdeg1 hx) Q₀
      have hQ₁ : IsInducedPath Q₁ :=
        isInducedPath_cons hQ₀ (handleX_adj_two g hdeg1 hx) hx_not hx_nadj
      have hy_not : y ∉ Q₁.support := fun hm ↦ by
        rw [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact hyx.ne rfl
        · obtain ⟨j, _, rfl⟩ := hsupp₀ y hm'; exact hyV ⟨j, rfl⟩
      have hy_nadj : ∀ z ∈ Q₁.support, z ≠ x → ¬ G.Adj y z := fun z hz hzx ↦ by
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact absurd rfl hzx
        · obtain ⟨j, hj, rfl⟩ := hsupp₀ z hz'
          have hj0 : j ≠ 0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl <;> decide
          exact handleY_not_adj_other g hdeg1 hy hj0
      let Q : G.Walk y (g 6) := Walk.cons hyx Q₁
      have hQ : IsInducedPath Q := isInducedPath_cons hQ₁ hyx hy_not hy_nadj
      have hnvx : ¬ G.Adj v x := hG.not_adj_of_commonNeighbor hvy hyx
      refine hlen5_false Q hQ (by simp [Q, Q₁, hlen₀']) fun z hz ↦ ?_
      rw [interiorVerts_cons hyx (by simp [Q₁, hlen₀']), Set.mem_insert_iff] at hz
      rcases hz with rfl | hz₁
      · exact ⟨fun h ↦ hv_other 2 (by decide) (h ▸ handleX_adj_two g hdeg1 hx), hnvx⟩
      · rw [interiorVerts_cons (handleX_adj_two g hdeg1 hx) (by omega : 1 ≤ Q₀.length),
          Set.mem_insert_iff] at hz₁
        rcases hz₁ with rfl | hz₀
        · exact ⟨fun h ↦ hv ⟨2, h⟩, hv_other 2 (by decide)⟩
        · obtain ⟨j, hj, rfl⟩ := hint₀ z hz₀
          exact ⟨fun h ↦ hv ⟨j, h⟩,
            hv_other j (mem_dropLast_decide (fun k ↦ k ≠ 6) hj (by decide))⟩
    · exact hv ⟨0, (hG.eq_of_two_commonNeighbors (fun h ↦ hyV ⟨7, h.symm⟩)
        hvy hvi h0y (g.map_adj_iff.mpr (by decide : petersenTwoModel.Adj 0 7))).symm⟩
  rcases hu₁ with hy₁ | hH₁ <;> rcases hu₂ with hy₂ | hH₂
  · exact hv ⟨0, (hG.eq_of_two_commonNeighbors hne hvu₁ hvu₂
      (handleY_adj_zero g hdeg1 hy₁) (handleY_adj_zero g hdeg1 hy₂)).symm⟩
  · rcases hH₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hy_vs_H hy₁ (by simp) hvu₁ hvu₂
  · rcases hH₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hy_vs_H hy₂ (by simp) hvu₂ hvu₁
  · have hmem : ∀ {w : V}, w ∈ ({g 0, g 1, g 4, g 5, g 6, g 7} : Set V) → ∃ i : Fin 8, w = g i := by
      rintro w (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    obtain ⟨i₁, rfl⟩ := hmem hH₁
    obtain ⟨i₂, rfl⟩ := hmem hH₂
    exact hne (congrArg g (hdeg1 v hv i₁ i₂ hvu₁ hvu₂))

private def induceMonoHom {D E : Set V} (h : D ⊆ E) : G.induce D →g G.induce E where
  toFun x := ⟨x.1, h x.2⟩
  map_rel' hadj := hadj

/-- Adding a vertex `v` adjacent to a vertex of `D` preserves connectedness of `G.induce D`. -/
lemma preconnected_insert_of_adj {D : Set V} {v d : V}
    (hD : (G.induce D).Preconnected) (hd : d ∈ D) (hvd : G.Adj v d) :
    (G.induce (insert v D)).Preconnected := by
  intro a b
  have hto_d : ∀ x : (insert v D : Set V),
      (G.induce (insert v D)).Reachable x ⟨d, Or.inr hd⟩ := by
    rintro ⟨x, rfl | hx⟩
    · exact SimpleGraph.Adj.reachable hvd
    · exact (hD ⟨x, hx⟩ ⟨d, hd⟩).map (induceMonoHom (Set.subset_insert v D))
  exact (hto_d a).trans (hto_d b).symm

/-- Post-Step-(3) handle contradiction (`arXiv:2201.11505`, lines 599–747): in a finite pentagraph
without a strong parity star-cutset, an embedded `petersenTwoModel` satisfying the degree-at-most-1
exterior condition cannot admit a $1$-$3$ handle `g 0 - y₁ - x₁ - g 2` together with a nonempty
connected exterior subset `Qint` adjacent to `x₁` and `g 3`, anticomplete to
`{g 0, g 1, g 4, g 5, g 6, g 7}`, and satisfying the $|F|$-minimality lower bound. -/
theorem petersenTwo_handle_contradiction [Finite V] (hG : IsPentagraph G)
    (hno_star : ¬ HasStrongParityStarCutset G) (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {x₁ y₁ : V} (hx₁ : x₁ ∈ handleX g) (hy₁ : y₁ ∈ handleY g) (hy₁x₁ : G.Adj y₁ x₁)
    {Qint : Set V} (hQne : Qint.Nonempty) (hQconn : (G.induce Qint).Preconnected)
    (hQsub : Qint ⊆ (Set.range g)ᶜ)
    (hx₁Q : ∃ q ∈ Qint, G.Adj x₁ q) (hg3Q : ∃ q ∈ Qint, G.Adj (g 3) q)
    (hQnoBH : ∀ i ∈ ({0, 1, 4, 5, 6, 7} : Set (Fin 8)), ∀ q ∈ Qint, ¬ G.Adj (g i) q)
    (hminF : ∀ S : Set V, S ⊆ (Set.range g)ᶜ → S.Nonempty → (G.induce S).Preconnected →
      (∃ a ∈ S, G.Adj (g 0) a) → (∃ b ∈ S, G.Adj (g 3) b) → Qint.ncard + 2 ≤ S.ncard) :
    False := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let X : Set V := handleX g
  let Y : Set V := handleY g
  let K : Set V := X ∪ {g 2, g 3}
  let B : Set V := Y ∪ {g 0, g 1, g 4, g 5, g 6, g 7}
  -- Y is anticomplete to Qint, and X is disjoint from Qint.
  have hQ_anti_Y : IsAnticomplete G Qint Y := by
    rw [isAnticomplete_iff]
    refine ⟨Set.disjoint_left.mpr fun z hzQ hzY ↦
      hQnoBH 0 (by simp) z hzQ (handleY_adj_zero g hdeg1 hzY), fun q hqQ y hyY hqy ↦ ?_⟩
    obtain ⟨q3, hq3, h3q⟩ := hg3Q
    have hle := hminF (insert y Qint)
      (Set.insert_subset (handleY_not_mem_range g hdeg1 hyY) hQsub)
      (Set.insert_nonempty y Qint) (preconnected_insert_of_adj hQconn hqQ hqy.symm)
      ⟨y, Set.mem_insert y Qint, handleY_adj_zero g hdeg1 hyY⟩
      ⟨q3, Set.mem_insert_of_mem y hq3, h3q⟩
    have hcard : (insert y Qint).ncard ≤ Qint.ncard + 1 := Set.ncard_insert_le y Qint
    omega
  have hQ_disj_K : Disjoint Qint K := Set.disjoint_left.mpr fun z hzQ hzK ↦ by
    rcases hzK with hzX | (rfl | rfl)
    · obtain ⟨y, hyY, hyz⟩ := exists_handleY_of_mem_handleX g hdeg1 hzX
      exact (isAnticomplete_iff.mp hQ_anti_Y).2 hzQ hyY hyz.symm
    · exact hQsub hzQ ⟨2, rfl⟩
    · exact hQsub hzQ ⟨3, rfl⟩
  have hQ_anti_B : IsAnticomplete G Qint B := by
    rw [isAnticomplete_iff]
    refine ⟨Set.disjoint_left.mpr fun z hzQ hzB ↦ ?_, fun q hqQ b hbB hqb ↦ ?_⟩
    · rcases hzB with hzY | hH
      · exact Set.disjoint_left.mp (isAnticomplete_iff.mp hQ_anti_Y).1 hzQ hzY
      · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hQsub hzQ ⟨_, rfl⟩
    · rcases hbB with hbY | hH
      · exact (isAnticomplete_iff.mp hQ_anti_Y).2 hqQ hbY hqb
      · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hQnoBH _ (by simp) q hqQ hqb.symm
  -- Choose maximal connected D ⊇ Qint disjoint from K and anticomplete to B.
  let good (D : Set V) : Prop :=
    Qint ⊆ D ∧ (G.induce D).Preconnected ∧ Disjoint D K ∧ IsAnticomplete G D B
  let fam : Finset (Finset V) := Finset.univ.filter (fun D ↦ good (D : Set V))
  have hfam_ne : fam.Nonempty := by
    refine ⟨Qint.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Set.coe_toFinset]
    exact ⟨subset_rfl, hQconn, hQ_disj_K, hQ_anti_B⟩
  obtain ⟨Dfin, hDfin_mem, hDfin_max⟩ := Finset.exists_max_image fam Finset.card hfam_ne
  let D : Set V := (Dfin : Set V)
  obtain ⟨hQD, hDconn, hDK, hDB⟩ := (Finset.mem_filter.mp hDfin_mem).2
  have hDne : D.Nonempty := hQne.mono hQD
  have hD_disj_B : Disjoint D B := (isAnticomplete_iff.mp hDB).1
  -- Since K is not a strong parity star-cutset, some v ∉ D ∪ K is adjacent to D.
  have hex_v : ∃ d ∈ D, ∃ v : V, G.Adj d v ∧ v ∉ D ∧ v ∉ K := by
    by_contra! hclosed
    exact hno_star (isStrongParityStarCutset_handleK_of_closed hG g hdeg1 hDne hDK hD_disj_B
      fun d hd v hdv ↦ by
        by_cases hvD : v ∈ D
        · exact Or.inl hvD
        · exact Or.inr (hclosed d hd v hdv hvD))
  obtain ⟨d₀, hd₀D, v, hd₀v, hvD, hvK⟩ := hex_v
  have hvB : v ∉ B := fun h ↦ (isAnticomplete_iff.mp hDB).2 hd₀D h hd₀v
  have hvH : v ∉ Set.range g := by
    rintro ⟨i, rfl⟩
    fin_cases i
    · exact hvB (Or.inr (by simp))
    · exact hvB (Or.inr (by simp))
    · exact hvK (Or.inr (Or.inl rfl))
    · exact hvK (Or.inr (Or.inr rfl))
    · exact hvB (Or.inr (by simp))
    · exact hvB (Or.inr (by simp))
    · exact hvB (Or.inr (by simp))
    · exact hvB (Or.inr (by simp))
  -- By maximality of D, v has a neighbor u ∈ B.
  have hex_u : ∃ u ∈ B, G.Adj v u := by
    by_contra! hnoB
    let D' : Finset V := insert v Dfin
    have hD'good : good (D' : Set V) := by
      have hD'eq : (D' : Set V) = insert v D := by simp [D', D]
      rw [hD'eq]
      refine ⟨hQD.trans (Set.subset_insert v D),
        preconnected_insert_of_adj hDconn hd₀D hd₀v.symm,
        Set.disjoint_insert_left.mpr ⟨hvK, hDK⟩, ?_⟩
      rw [isAnticomplete_iff]
      refine ⟨Set.disjoint_insert_left.mpr ⟨hvB, hD_disj_B⟩, fun a ha b hb hab ↦ ?_⟩
      rcases ha with rfl | haD
      · exact hnoB b hb hab
      · exact (isAnticomplete_iff.mp hDB).2 haD hb hab
    have hle := hDfin_max D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'good⟩)
    have hcard : D'.card = Dfin.card + 1 := Finset.card_insert_of_notMem (by simpa [D] using hvD)
    omega
  obtain ⟨u, huB, hvu⟩ := hex_u
  have hn2v : ¬ G.Adj (g 2) v := by
    intro h2v
    rcases huB with huY | hH
    · obtain ⟨x, hxX, hux⟩ := exists_handleX_of_mem_handleY g hdeg1 huY
      have hu_ne2 : u ≠ g 2 := fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨2, h.symm⟩
      have hvx : v = x := hG.eq_of_two_commonNeighbors hu_ne2 hvu h2v.symm hux.symm
        (handleX_adj_two g hdeg1 hxX)
      exact hvK (Or.inl (hvx ▸ hxX))
    · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (hdeg1 v hvH _ 2 hvu h2v.symm) (by decide)
  have hu_uniq : ∀ w ∈ B, G.Adj v w → w = u := fun w hw hvw ↦
    unique_neighbor_in_B hG g hdeg1 hvH hw huB hvw hvu
  let Dv : Set V := insert v D
  have hDv_conn : (G.induce Dv).Preconnected := preconnected_insert_of_adj hDconn hd₀D hd₀v.symm
  have hDv_sub : Dv ⊆ (Set.range g)ᶜ := by
    rintro z (rfl | hzD)
    · exact hvH
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
      · exact Set.disjoint_left.mp hDK hzD (Or.inr (Or.inl rfl))
      · exact Set.disjoint_left.mp hDK hzD (Or.inr (Or.inr rfl))
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
      · exact Set.disjoint_left.mp hD_disj_B hzD (Or.inr (by simp))
  have hDv_disj_X : Disjoint Dv X := Set.disjoint_insert_left.mpr
    ⟨fun h ↦ hvK (Or.inl h), hDK.mono_right Set.subset_union_left⟩
  have hDv_anti_Bu : IsAnticomplete G Dv (B \ {u}) := by
    rw [isAnticomplete_iff]
    refine ⟨Set.disjoint_insert_left.mpr ⟨fun h ↦ hvB h.1, hD_disj_B.mono_right Set.sdiff_subset⟩,
      fun a ha b hb hab ↦ ?_⟩
    rcases ha with rfl | haD
    · exact hb.2 (hu_uniq b hb.1 hab)
    · exact (isAnticomplete_iff.mp hDB).2 haD hb.1 hab
  have hlen3_Dv : ∀ {i j : Fin 8} {p : G.Walk (g i) (g j)}, IsInducedPath p → 2 ≤ p.length →
      interiorVerts p ⊆ Dv → 3 ≤ p.length := by
    intro i j p hp h2 hint
    by_contra! hlt
    obtain ⟨a, ha, hia, haj⟩ := interiorVerts_length_two (by omega : p.length = 2)
    have haDv : a ∈ Dv := hint (ha ▸ Set.mem_singleton a)
    exact (hp.ne_and_not_adj_of_two_le_length h2).1
      (congrArg g (hdeg1 a (hDv_sub haDv) i j hia.symm haj))
  have anti_of_sub_Bu : ∀ {a b : V} {P Q : G.Walk a b}, interiorVerts P ⊆ Dv →
      interiorVerts Q ⊆ B \ {u} → IsAnticomplete G (interiorVerts P) (interiorVerts Q) :=
    fun hP hQ ↦ hDv_anti_Bu.mono hP hQ
  obtain ⟨q₂, hq₂Q, hx₁q₂⟩ := hx₁Q
  obtain ⟨q₃, hq₃Q, h3q₃⟩ := hg3Q
  -- Helper for bullets 1, 2, 3 (u ∈ {g 4, g 5, g 6}):
  have hbullet123 : ∀ {i : Fin 8}, u = g i → i ∈ ({4, 5, 6} : Set (Fin 8)) →
      ∀ (t₁ t₂ : List (Fin 8)), isModelInducedPath 0 t₁ i = true →
        isModelInducedPath 0 t₂ i = true → 2 ≤ t₁.length → 2 ≤ t₂.length →
        t₁.length % 2 ≠ t₂.length % 2 → (2 : Fin 8) ∉ 0 :: t₁ → (2 : Fin 8) ∉ 0 :: t₂ →
        t₁.dropLast.all (fun j ↦ decide ((j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) ∧
          j ≠ i)) = true →
        t₂.dropLast.all (fun j ↦ decide ((j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) ∧
          j ≠ i)) = true → False := by
    intro i rfl hi t₁ t₂ ht₁ ht₂ hl₁ hl₂ hpar h2₁ h2₂ hB₁ hB₂
    have hi2 : i ≠ 2 := by rcases hi with rfl | rfl | rfl <;> decide
    have hi0 : i ≠ 0 := by rcases hi with rfl | rfl | rfl <;> decide
    obtain ⟨R, hR, hR2, hRint⟩ := exists_isInducedPath_interior_subset Dv
      (fun h ↦ handleX_not_mem_range g hdeg1 hx₁ ⟨i, h.symm⟩)
      (handleX_not_adj_other g hdeg1 hx₁ hi2)
      (Or.inr (hQD hq₂Q)) (Or.inl rfl) hx₁q₂ hvu
      (hDv_conn ⟨q₂, Or.inr (hQD hq₂Q)⟩ ⟨v, Or.inl rfl⟩)
    obtain ⟨Q₁, hQ₁, hQ₁l, hQ₁i⟩ := exists_xy_model_path g
      (handleX_not_mem_range g hdeg1 hx₁) (handleY_not_mem_range g hdeg1 hy₁)
      hy₁x₁.symm (handleY_adj_zero g hdeg1 hy₁).symm
      (fun j hj ↦ handleX_not_adj_other g hdeg1 hx₁ hj)
      (fun j hj ↦ handleY_not_adj_other g hdeg1 hy₁ hj) ht₁ (by omega) h2₁
    obtain ⟨Q₂, hQ₂, hQ₂l, hQ₂i⟩ := exists_xy_model_path g
      (handleX_not_mem_range g hdeg1 hx₁) (handleY_not_mem_range g hdeg1 hy₁)
      hy₁x₁.symm (handleY_adj_zero g hdeg1 hy₁).symm
      (fun j hj ↦ handleX_not_adj_other g hdeg1 hx₁ hj)
      (fun j hj ↦ handleY_not_adj_other g hdeg1 hy₁ hj) ht₂ (by omega) h2₂
    have hsubQ : ∀ {Q : G.Walk x₁ (g i)} {t : List (Fin 8)},
        (∀ z ∈ interiorVerts Q, z = y₁ ∨ z = g 0 ∨ ∃ j ∈ t.dropLast, z = g j) →
        t.dropLast.all (fun j ↦ decide ((j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) ∧
          j ≠ i)) = true → interiorVerts Q ⊆ B \ {g i} := by
      intro Q t hQi hBt z hz
      rcases hQi z hz with rfl | rfl | ⟨j, hj, rfl⟩
      · exact ⟨Or.inl hy₁, fun h ↦ handleY_not_mem_range g hdeg1 hy₁ ⟨i, h.symm⟩⟩
      · exact ⟨Or.inr (by simp), g.injective.ne hi0.symm⟩
      · obtain ⟨hjB, hji⟩ := mem_dropLast_decide
          (fun k ↦ (k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) ∧ k ≠ i) hj hBt
        refine ⟨Or.inr ?_, g.injective.ne hji⟩
        rcases hjB with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hG.false_of_two_induced_paths hR hQ₁ hQ₂ hR2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (anti_of_sub_Bu hRint (hsubQ hQ₁i hB₁)) (anti_of_sub_Bu hRint (hsubQ hQ₂i hB₂))
  -- Split on u ∈ Y ∪ {g 0, g 1, g 4, g 5, g 6, g 7}:
  rcases huB with huY | hH
  · -- Bullets 6 & 7: u ∈ Y.
    have hd_u23 : Disjoint ({u} : Set V) {g 2, g 3} := Set.disjoint_singleton_left.mpr fun h ↦ by
      rcases h with rfl | rfl <;> exact handleY_not_mem_range g hdeg1 huY ⟨_, rfl⟩
    have ha_u23 : ∀ a ∈ ({u} : Set V), ∀ b ∈ ({g 2, g 3} : Set V), ¬ G.Adj a b := by
      rintro a rfl b (rfl | rfl)
      · exact handleY_not_adj_other g hdeg1 huY (by decide)
      · exact handleY_not_adj_other g hdeg1 huY (by decide)
    have huniq₂ : ∀ z ∈ Dv, ∀ a ∈ ({g 2, g 3} : Set V), ∀ b ∈ ({g 2, g 3} : Set V),
        G.Adj z a → G.Adj z b → a = b := by
      rintro z hz a (rfl | rfl) b (rfl | rfl) hza hzb
      · rfl
      · exact absurd (hdeg1 z (hDv_sub hz) 2 3 hza hzb) (by decide)
      · exact absurd (hdeg1 z (hDv_sub hz) 3 2 hza hzb) (by decide)
      · rfl
    obtain ⟨u', hu', w, hw, S, hS, hS2, hSint, _, hno_other⟩ :=
      exists_isInducedPath_between_sets hd_u23 ha_u23
        (fun _ _ a ha b hb _ _ ↦
          (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
        huniq₂ (Set.mem_singleton u) (Or.inr rfl) (Or.inl rfl) (Or.inr (hQD hq₃Q))
        hvu.symm h3q₃.symm (hDv_conn ⟨v, Or.inl rfl⟩ ⟨q₃, Or.inr (hQD hq₃Q)⟩)
    obtain rfl : u' = u := hu'
    rcases hw with rfl | rfl
    · -- Bullet 7: u ∈ Y, w = g 2.
      have hS3 : 3 ≤ S.length := by
        by_contra! hlt
        obtain ⟨z, hzint, huz, hz2⟩ := interiorVerts_length_two (by omega : S.length = 2)
        rcases hSint (hzint ▸ Set.mem_singleton z) with rfl | hzD
        · exact hn2v hz2.symm
        · exact (isAnticomplete_iff.mp hDB).2 hzD (Or.inl huY) huz.symm
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_y_model_path g
        (handleY_not_mem_range g hdeg1 huY) (handleY_adj_zero g hdeg1 huY).symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 huY hj)
        (by decide : isModelInducedPath 0 [1, 2] 2 = true) (by decide)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_y_model_path g
        (handleY_not_mem_range g hdeg1 huY) (handleY_adj_zero g hdeg1 huY).symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 huY hj)
        (by decide : isModelInducedPath 0 [7, 3, 2] 2 = true) (by decide)
      have hQ₁l' : Q₁.length = 3 := hQ₁l
      have hQ₂l' : Q₂.length = 4 := hQ₂l
      have hanti₁ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₁) :=
        anti_of_sub_Bu hSint fun z hz ↦ by
          rcases hQ₁i z hz with rfl | ⟨j, hj, rfl⟩
          · exact ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨0, h⟩⟩
          · have hj1 : j = 1 := mem_dropLast_decide (fun k ↦ k = 1) hj (by decide)
            subst hj1; exact ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨1, h⟩⟩
      have hanti₂ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₂) := by
        rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzS hzQ ↦ ?_, fun a haS b hbQ hab ↦ ?_⟩
        · rcases hQ₂i z hzQ with rfl | ⟨j, _, rfl⟩ <;> exact hDv_sub (hSint hzS) ⟨_, rfl⟩
        · rcases hQ₂i b hbQ with rfl | ⟨j, hj, rfl⟩
          · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
              ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨0, h⟩⟩ hab
          · have hj' : j = 7 ∨ j = 3 := mem_dropLast_decide (fun k ↦ k = 7 ∨ k = 3) hj (by decide)
            rcases hj' with rfl | rfl
            · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
                ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨7, h⟩⟩ hab
            · exact hno_other (g 3) (Or.inr rfl) (g.injective.ne (by decide)) a haS hab.symm
      exact hG.false_of_two_induced_paths hS hQ₁ hQ₂ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hanti₁ hanti₂
    · -- Bullet 6: u ∈ Y, w = g 3.
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_y_model_path g
        (handleY_not_mem_range g hdeg1 huY) (handleY_adj_zero g hdeg1 huY).symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 huY hj)
        (by decide : isModelInducedPath 0 [1, 5, 4, 3] 3 = true) (by decide)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_y_model_path g
        (handleY_not_mem_range g hdeg1 huY) (handleY_adj_zero g hdeg1 huY).symm
        (fun j hj ↦ handleY_not_adj_other g hdeg1 huY hj)
        (by decide : isModelInducedPath 0 [1, 2, 3] 3 = true) (by decide)
      have hQ₁l' : Q₁.length = 5 := hQ₁l
      have hQ₂l' : Q₂.length = 4 := hQ₂l
      have hanti₁ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₁) :=
        anti_of_sub_Bu hSint fun z hz ↦ by
          rcases hQ₁i z hz with rfl | ⟨j, hj, rfl⟩
          · exact ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨0, h⟩⟩
          · have hj' : j = 1 ∨ j = 5 ∨ j = 4 :=
              mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 5 ∨ k = 4) hj (by decide)
            rcases hj' with rfl | rfl | rfl <;>
              exact ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨_, h⟩⟩
      have hanti₂ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₂) := by
        rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzS hzQ ↦ ?_, fun a haS b hbQ hab ↦ ?_⟩
        · rcases hQ₂i z hzQ with rfl | ⟨j, _, rfl⟩ <;> exact hDv_sub (hSint hzS) ⟨_, rfl⟩
        · rcases hQ₂i b hbQ with rfl | ⟨j, hj, rfl⟩
          · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
              ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨0, h⟩⟩ hab
          · have hj' : j = 1 ∨ j = 2 := mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 2) hj (by decide)
            rcases hj' with rfl | rfl
            · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
                ⟨Or.inr (by simp), fun h ↦ handleY_not_mem_range g hdeg1 huY ⟨1, h⟩⟩ hab
            · exact hno_other (g 2) (Or.inl rfl) (g.injective.ne (by decide)) a haS hab.symm
      exact hG.false_of_two_induced_paths hS hQ₁ hQ₂ hS2 (by omega) (by omega)
        (by omega) (by omega) (by omega) hanti₁ hanti₂
  · rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
    · -- Bullets 8 & 9: u = g 0.
      have hd_023 : Disjoint ({g 0} : Set V) {g 2, g 3} :=
        Set.disjoint_singleton_left.mpr fun h ↦ by
        rcases h with h2 | h3
        · exact absurd (g.injective h2) (by decide)
        · exact absurd (g.injective h3) (by decide)
      have ha_023 : ∀ a ∈ ({g 0} : Set V), ∀ b ∈ ({g 2, g 3} : Set V), ¬ G.Adj a b := by
        rintro a rfl b (rfl | rfl) h <;> exact absurd (g.map_adj_iff.mp h) (by decide)
      have huniq₂ : ∀ z ∈ Dv, ∀ a ∈ ({g 2, g 3} : Set V), ∀ b ∈ ({g 2, g 3} : Set V),
          G.Adj z a → G.Adj z b → a = b := by
        rintro z hz a (rfl | rfl) b (rfl | rfl) hza hzb
        · rfl
        · exact absurd (hdeg1 z (hDv_sub hz) 2 3 hza hzb) (by decide)
        · exact absurd (hdeg1 z (hDv_sub hz) 3 2 hza hzb) (by decide)
        · rfl
      obtain ⟨u', hu', w, hw, S, hS, hS2, hSint, _, hno_other⟩ :=
        exists_isInducedPath_between_sets hd_023 ha_023
          (fun _ _ a ha b hb _ _ ↦
            (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
          huniq₂ (Set.mem_singleton (g 0)) (Or.inr rfl) (Or.inl rfl) (Or.inr (hQD hq₃Q))
          hvu.symm h3q₃.symm (hDv_conn ⟨v, Or.inl rfl⟩ ⟨q₃, Or.inr (hQD hq₃Q)⟩)
      obtain rfl : u' = g 0 := hu'
      rcases hw with rfl | rfl
      · -- Bullet 9: u = g 0, w = g 2.
        have hS3 : 3 ≤ S.length := hlen3_Dv hS hS2 hSint
        obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
          (by decide : isModelInducedPath 0 [1, 2] 2 = true)
        obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
          (by decide : isModelInducedPath 0 [7, 3, 2] 2 = true)
        have hQ₁l' : Q₁.length = 2 := hQ₁l
        have hQ₂l' : Q₂.length = 3 := hQ₂l
        have hanti₁ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₁) :=
          anti_of_sub_Bu hSint fun z hz ↦ by
            obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
            have hj1 : j = 1 := mem_dropLast_decide (fun k ↦ k = 1) hj (by decide)
            subst hj1; exact ⟨Or.inr (by simp), g.injective.ne (by decide)⟩
        have hanti₂ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₂) := by
          rw [isAnticomplete_iff]
          refine ⟨Set.disjoint_left.mpr fun z hzS hzQ ↦ by
            obtain ⟨j, _, rfl⟩ := hQ₂i z hzQ; exact hDv_sub (hSint hzS) ⟨j, rfl⟩,
            fun a haS b hbQ hab ↦ ?_⟩
          obtain ⟨j, hj, rfl⟩ := hQ₂i b hbQ
          have hj' : j = 7 ∨ j = 3 := mem_dropLast_decide (fun k ↦ k = 7 ∨ k = 3) hj (by decide)
          rcases hj' with rfl | rfl
          · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
              ⟨Or.inr (by simp), g.injective.ne (by decide)⟩ hab
          · exact hno_other (g 3) (Or.inr rfl) (g.injective.ne (by decide)) a haS hab.symm
        have hev3 := hG.even_length_add_of_isInducedPath hS hQ₂ (by omega) (by omega)
          (by omega) hanti₂
        have hoddS : Odd S.length := by
          rw [hQ₂l', Nat.even_iff] at hev3; rw [Nat.odd_iff]; omega
        have hodd2 : Odd (S.length + Q₁.length) := by
          rw [hQ₁l']; obtain ⟨k, hk⟩ := hoddS; exact ⟨k + 1, by omega⟩
        have h5 := hG.length_add_eq_five_of_odd hS hQ₁ (by omega) (by omega) hodd2 hanti₁
        obtain ⟨a, b, _, ha, hb, _, h0a, hab, hb2⟩ :=
          interiorVerts_length_three (isInducedPath_iff.mp hS).1 (by omega : S.length = 3)
        have hbX : b ∈ X := (mem_handleX_iff g hdeg1).mpr
          ⟨hDv_sub (hSint hb), hb2, a, hDv_sub (hSint ha), h0a, hab⟩
        exact Set.disjoint_left.mp hDv_disj_X (hSint hb) hbX
      · -- Bullet 8: u = g 0, w = g 3.
        have hS3 : 3 ≤ S.length := hlen3_Dv hS hS2 hSint
        obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
          (by decide : isModelInducedPath 0 [1, 5, 4, 3] 3 = true)
        obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
          (by decide : isModelInducedPath 0 [1, 2, 3] 3 = true)
        have hQ₁l' : Q₁.length = 4 := hQ₁l
        have hQ₂l' : Q₂.length = 3 := hQ₂l
        have hanti₁ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₁) :=
          anti_of_sub_Bu hSint fun z hz ↦ by
            obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
            have hj' : j = 1 ∨ j = 5 ∨ j = 4 :=
              mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 5 ∨ k = 4) hj (by decide)
            rcases hj' with rfl | rfl | rfl <;>
              exact ⟨Or.inr (by simp), g.injective.ne (by decide)⟩
        have hanti₂ : IsAnticomplete G (interiorVerts S) (interiorVerts Q₂) := by
          rw [isAnticomplete_iff]
          refine ⟨Set.disjoint_left.mpr fun z hzS hzQ ↦ by
            obtain ⟨j, _, rfl⟩ := hQ₂i z hzQ; exact hDv_sub (hSint hzS) ⟨j, rfl⟩,
            fun a haS b hbQ hab ↦ ?_⟩
          obtain ⟨j, hj, rfl⟩ := hQ₂i b hbQ
          have hj' : j = 1 ∨ j = 2 := mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 2) hj (by decide)
          rcases hj' with rfl | rfl
          · exact (isAnticomplete_iff.mp hDv_anti_Bu).2 (hSint haS)
              ⟨Or.inr (by simp), g.injective.ne (by decide)⟩ hab
          · exact hno_other (g 2) (Or.inl rfl) (g.injective.ne (by decide)) a haS hab.symm
        exact hG.false_of_two_induced_paths hS hQ₁ hQ₂ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hanti₁ hanti₂
    · -- Bullet 5: u = g 1.
      obtain ⟨T, hT, hT2, hTint⟩ := exists_isInducedPath_interior_subset Dv
        (g.injective.ne (by decide))
        (fun h ↦ (by decide : ¬ petersenTwoModel.Adj 3 1) (g.map_adj_iff.mp h))
        (Or.inr (hQD hq₃Q)) (Or.inl rfl) h3q₃ hvu
        (hDv_conn ⟨q₃, Or.inr (hQD hq₃Q)⟩ ⟨v, Or.inl rfl⟩)
      have hT3 : 3 ≤ T.length := hlen3_Dv hT hT2 hTint
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 3 [7, 6, 5, 1] 1 = true)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 3 [4, 5, 1] 1 = true)
      have hQ₁l' : Q₁.length = 4 := hQ₁l
      have hQ₂l' : Q₂.length = 3 := hQ₂l
      have hanti₁ : IsAnticomplete G (interiorVerts T) (interiorVerts Q₁) :=
        anti_of_sub_Bu hTint fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
          have hj' : j = 7 ∨ j = 6 ∨ j = 5 :=
            mem_dropLast_decide (fun k ↦ k = 7 ∨ k = 6 ∨ k = 5) hj (by decide)
          rcases hj' with rfl | rfl | rfl <;> exact ⟨Or.inr (by simp), g.injective.ne (by decide)⟩
      have hanti₂ : IsAnticomplete G (interiorVerts T) (interiorVerts Q₂) :=
        anti_of_sub_Bu hTint fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₂i z hz
          have hj' : j = 4 ∨ j = 5 := mem_dropLast_decide (fun k ↦ k = 4 ∨ k = 5) hj (by decide)
          rcases hj' with rfl | rfl <;> exact ⟨Or.inr (by simp), g.injective.ne (by decide)⟩
      exact hG.false_of_two_induced_paths hT hQ₁ hQ₂ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hanti₁ hanti₂
    · -- Bullet 1: u = g 4.
      exact hbullet123 rfl (by simp) [7, 6, 5, 4] [1, 5, 4] (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- Bullet 2: u = g 5.
      exact hbullet123 rfl (by simp) [7, 6, 5] [1, 5] (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- Bullet 3: u = g 6.
      exact hbullet123 rfl (by simp) [7, 6] [1, 5, 6] (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- Bullet 4: u = g 7.
      let Dvx : Set V := insert x₁ Dv
      have hDvx_conn : (G.induce Dvx).Preconnected :=
        preconnected_insert_of_adj hDv_conn (Or.inr (hQD hq₂Q)) hx₁q₂
      have hDvx_sub : Dvx ⊆ (Set.range g)ᶜ :=
        Set.insert_subset (handleX_not_mem_range g hdeg1 hx₁) hDv_sub
      obtain ⟨T, hT, hT2, hTint⟩ := exists_isInducedPath_interior_subset Dvx
        (g.injective.ne (by decide))
        (fun h ↦ (by decide : ¬ petersenTwoModel.Adj 2 7) (g.map_adj_iff.mp h))
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (handleX_adj_two g hdeg1 hx₁).symm hvu
        (hDvx_conn ⟨x₁, Or.inl rfl⟩ ⟨v, Or.inr (Or.inl rfl)⟩)
      have hT3 : 3 ≤ T.length := by
        by_contra! hlt
        obtain ⟨a, ha, h2a, ha7⟩ := interiorVerts_length_two (by omega : T.length = 2)
        have haDvx : a ∈ Dvx := hTint (ha ▸ Set.mem_singleton a)
        exact absurd (hdeg1 a (hDvx_sub haDvx) 2 7 h2a.symm ha7) (by decide)
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 2 [1, 5, 6, 7] 7 = true)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 2 [1, 0, 7] 7 = true)
      have hQ₁l' : Q₁.length = 4 := hQ₁l
      have hQ₂l' : Q₂.length = 3 := hQ₂l
      have hanti_Dvx : ∀ {Q : G.Walk (g 2) (g 7)},
          (∀ z ∈ interiorVerts Q, ∃ j ∈ ({0, 1, 5, 6} : Set (Fin 8)), z = g j) →
          IsAnticomplete G (interiorVerts T) (interiorVerts Q) := by
        intro Q hQsub
        rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzT hzQ ↦ by
          obtain ⟨j, _, rfl⟩ := hQsub z hzQ; exact hDvx_sub (hTint hzT) ⟨j, rfl⟩,
          fun a haT b hbQ hab ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := hQsub b hbQ
        rcases hTint haT with rfl | haDv
        · have hj2 : j ≠ 2 := by rcases hj with rfl | rfl | rfl | rfl <;> decide
          exact handleX_not_adj_other g hdeg1 hx₁ hj2 hab
        · refine (isAnticomplete_iff.mp hDv_anti_Bu).2 haDv ⟨Or.inr ?_, g.injective.ne ?_⟩ hab
          · rcases hj with rfl | rfl | rfl | rfl <;> simp
          · rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hanti₁ := hanti_Dvx fun z hz ↦ by
        obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
        have hj' : j = 1 ∨ j = 5 ∨ j = 6 :=
          mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 5 ∨ k = 6) hj (by decide)
        rcases hj' with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      have hanti₂ := hanti_Dvx fun z hz ↦ by
        obtain ⟨j, hj, rfl⟩ := hQ₂i z hz
        have hj' : j = 1 ∨ j = 0 := mem_dropLast_decide (fun k ↦ k = 1 ∨ k = 0) hj (by decide)
        rcases hj' with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      exact hG.false_of_two_induced_paths hT hQ₁ hQ₂ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hanti₁ hanti₂

end Step4AndElimination

end Papers.arxiv_2201_11505
