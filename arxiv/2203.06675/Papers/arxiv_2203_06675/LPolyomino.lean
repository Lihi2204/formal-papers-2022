module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Miller, Mitchel O'Connor, Nathan
   Shank, "Clumsy Packing of Polyominoes in Finite Space", arXiv:2203.06675,
   https://arxiv.org/abs/2203.06675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06675.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Clumsy Packing of Polyominoes: L Polyominoes

This module formalizes the $L$-polyomino results from Section 3.2 and Section 4.2 of
Emma Miller, Mitchel O'Connor, and Nathan Shank, *"Clumsy Packing of Polyominoes in Finite Space"*
(`arXiv:2203.06675`).

## Main declarations

- `Papers.arxiv_2203_06675.lPoly`, `Papers.arxiv_2203_06675.lPolyAt`: the canonical
  $L$-polyomino $L_{a,b}$ of size $a + b + 1$ anchored at $(1, 1)$ and its anchored shifts.
- `Papers.arxiv_2203_06675.lRot1`, `Papers.arxiv_2203_06675.lRot2`,
  `Papers.arxiv_2203_06675.lRot3`, `Papers.arxiv_2203_06675.lRot1At`,
  `Papers.arxiv_2203_06675.lRot2At`, `Papers.arxiv_2203_06675.lRot3At`: explicit $90^\circ$,
  $180^\circ$, and $270^\circ$ clockwise rotations of $L_{a,b}$, proofs of their equivalence to
  `rotatePolyomino`, and full classification `freeEquiv_lPoly_iff`.
- `Papers.arxiv_2203_06675.cpFixed_lPoly_diag`: $cp^{fix}(L_{a,a}) = 1$ for all $a \in \mathbb{N}$
  (and in particular $a \ge 1$).
- `Papers.arxiv_2203_06675.div_three_le_cpFixed_lPoly_one`: $\lfloor b / 3 \rfloor \le
  cp^{fix}(L_{1,b})$ for all $b \in \mathbb{N}$.
- `Papers.arxiv_2203_06675.two_le_cpFree_lPoly`: $2 \le cp^{free}(L_{a,b})$ for $1 \le a \le b$.
- `Papers.arxiv_2203_06675.cpFree_lPoly_diag`: $cp^{free}(L_{a,a}) = 2$ for $a \ge 1$.
- `Papers.arxiv_2203_06675.cpFree_lPoly_one_bounds`: $2 \le cp^{free}(L_{1,b}) \le 4$ for
  $b \ge 1$.
- `Papers.arxiv_2203_06675.cpFree_lPoly_bounds`: $2 \le cp^{free}(L_{a,b}) \le 5$ for
  $1 \le a \le b$.
- `Papers.arxiv_2203_06675.l36FreePacking`, `Papers.arxiv_2203_06675.cpFree_lPoly_three_six_le`,
  `Papers.arxiv_2203_06675.l27FreePacking`, `Papers.arxiv_2203_06675.cpFree_lPoly_two_seven_le`:
  explicit $3$-piece free packing of $L_{3,6}$ and $4$-piece free packing of $L_{2,7}$ on the
  $10 \times 10$ board.
- `Papers.arxiv_2203_06675.fixedLConjectureProp`,
  `Papers.arxiv_2203_06675.not_fixedLConjectureProp`: formal statement of the Section 4.2
  fixed-$L$ upper-bound conjecture for $b < a$ and its refutation at $a = 2, b = 1$.

## Source correspondence

- `PolyPaperMarch2022.tex`:
  - Section 3.2 (*$L$ Polyominoes*):
    - Definition (`def:L polyomino`) and rotations: `lPoly`, `lRot1`, `lRot2`, `lRot3`,
      `lPolyAt`, `lRot1At`, `lRot2At`, `lRot3At`, `freeEquiv_lPoly_iff`.
    - Fixed diagonal theorem (`thm:fixed L polyominoes a=b`): `cpFixed_lPoly_diag`.
    - Narrow fixed lower bound observation: `div_three_le_cpFixed_lPoly_one`.
    - Free lower-bound lemma (`lem:freeL2`): `two_le_cpFree_lPoly`.
    - Free diagonal theorem (`thm:free L polyominoes a=b`): `cpFree_lPoly_diag`.
    - General free bounds theorem (`thm:free L polyominoes`): `cpFree_lPoly_bounds`.
    - $a = 1$ free bounds corollary (`col:free L polyominoes a=1`): `cpFree_lPoly_one_bounds`.
    - $L_{3,6}$ and $L_{2,7}$ examples: `l36FreePacking`, `cpFree_lPoly_three_six_le`,
      `l27FreePacking`, `cpFree_lPoly_two_seven_le`.
  - Section 4.2 (*$L$ Polyominoes*):
    - Fixed conjecture (`conj:fixed L polyominoes`): `fixedLConjectureProp`,
      `not_fixedLConjectureProp`.

## Formalization Notes

In Section 3.2 (`thm:free L polyominoes`), the $5$-piece proof construction applies to
$2 \le a < b$ (the statement $2 \le cp^{free}(L_{a,b}) \le 5$ holds for all $1 \le a \le b$ by
combining $a = 1$, $a = b$, and $2 \le a < b$). In Section 4.2 (`conj:fixed L polyominoes`), the
conjectured fixed upper bound for $b < a$ is refuted by `not_fixedLConjectureProp`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06675

open Combinatorics.Grid

/-! ### Definition and basic properties of L polyominoes -/

section LPolyDef

/-- The $L$-polyomino $L_{a,b} = \{C_{i,1} : 1 \le i \le a + 1\} \cup \{C_{1,j} : 1 < j \le b + 1\}$
with horizontal leg length $a + 1$, vertical leg length $b + 1$, and anchor $C_{1,1}$. -/
def lPoly (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 ((a : ℤ) + 1) ×ˢ {1}) ∪ ({1} ×ˢ Finset.Icc 2 ((b : ℤ) + 1))

/-- Definitional unfolding of `lPoly`. -/
lemma lPoly_def (a b : ℕ) :
    lPoly a b = (Finset.Icc 1 ((a : ℤ) + 1) ×ˢ {1}) ∪ ({1} ×ˢ Finset.Icc 2 ((b : ℤ) + 1)) := rfl

/-- Membership characterization for `lPoly`. -/
@[simp, grind =] lemma mem_lPoly {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ lPoly a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ (a : ℤ) + 1 ∧ v.2 = 1) ∨
        (v.1 = 1 ∧ 2 ≤ v.2 ∧ v.2 ≤ (b : ℤ) + 1) := by
  simp only [lPoly_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- The anchor $(1, 1)$ always belongs to `lPoly a b`. -/
lemma anchor_mem_lPoly (a b : ℕ) : (1, 1) ∈ lPoly a b := by
  rw [mem_lPoly]
  exact Or.inl ⟨le_rfl, by omega, rfl⟩

/-- Every `lPoly a b` is nonempty. -/
@[simp] lemma lPoly_nonempty (a b : ℕ) : (lPoly a b).Nonempty :=
  ⟨(1, 1), anchor_mem_lPoly a b⟩

/-- The cardinality of `lPoly a b` is $a + b + 1$. -/
@[simp, grind =] lemma card_lPoly (a b : ℕ) : (lPoly a b).card = a + b + 1 := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (a + 1) ×ˢ {(1 : ℤ)})
      ({(1 : ℤ)} ×ˢ Finset.Icc (2 : ℤ) (b + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at hv₁ hv₂
    omega
  rw [lPoly_def, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, mul_one, one_mul, Int.card_Icc, Int.card_Icc]
  omega

private lemma mem_lPoly_one_add_fst {a b k : ℕ} (hk : k ≤ a) :
    (1 + (k : ℤ), 1) ∈ lPoly a b :=
  mem_lPoly.mpr (Or.inl ⟨by omega, by omega, rfl⟩)

private lemma mem_lPoly_one_add_snd {a b k : ℕ} (hk : k ≤ b) :
    (1, 1 + (k : ℤ)) ∈ lPoly a b := by
  rcases k with _ | k
  · simp
  · exact mem_lPoly.mpr (Or.inr ⟨rfl, by push_cast; omega, by push_cast; omega⟩)

private lemma reachable_lPoly_horiz {a b : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ a),
      (polyominoGraph (lPoly a b)).Reachable
        ⟨(1, 1), anchor_mem_lPoly a b⟩
        ⟨(1 + (k : ℤ), 1), mem_lPoly_one_add_fst hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ a := by omega
    have hprev := reachable_lPoly_horiz (b := b) k hk'
    have hadj : (polyominoGraph (lPoly a b)).Adj
        ⟨(1 + (k : ℤ), 1), mem_lPoly_one_add_fst hk'⟩
        ⟨(1 + ((k + 1 : ℕ) : ℤ), 1), mem_lPoly_one_add_fst hk⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj]
      push_cast
      omega
    exact hprev.trans hadj.reachable

private lemma reachable_lPoly_vert {a b : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ b),
      (polyominoGraph (lPoly a b)).Reachable
        ⟨(1, 1), anchor_mem_lPoly a b⟩
        ⟨(1, 1 + (k : ℤ)), mem_lPoly_one_add_snd hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ b := by omega
    have hprev := reachable_lPoly_vert (a := a) k hk'
    have hadj : (polyominoGraph (lPoly a b)).Adj
        ⟨(1, 1 + (k : ℤ)), mem_lPoly_one_add_snd hk'⟩
        ⟨(1, 1 + ((k + 1 : ℕ) : ℤ)), mem_lPoly_one_add_snd hk⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj]
      push_cast
      omega
    exact hprev.trans hadj.reachable

/-- Every `lPoly a b` is a connected polyomino. -/
lemma isPolyomino_lPoly (a b : ℕ) : IsPolyomino (lPoly a b) := by
  refine ⟨lPoly_nonempty a b, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(1, 1), anchor_mem_lPoly a b⟩, fun u ↦ ?_⟩
  have hu := mem_lPoly.mp u.2
  rcases hu with ⟨hx1, hxa, hy⟩ | ⟨hx, hy2, hyb⟩
  · have hle : (u.1.1 - 1).toNat ≤ a := by omega
    have hr := reachable_lPoly_horiz (a := a) (b := b) (u.1.1 - 1).toNat hle
    have heq : (⟨(1 + ((u.1.1 - 1).toNat : ℤ), 1),
        mem_lPoly_one_add_fst hle⟩ : lPoly a b) = u := by
      apply Subtype.ext
      ext <;> dsimp <;> omega
    rwa [heq] at hr
  · have hle : (u.1.2 - 1).toNat ≤ b := by omega
    have hr := reachable_lPoly_vert (a := a) (b := b) (u.1.2 - 1).toNat hle
    have heq : (⟨(1, 1 + ((u.1.2 - 1).toNat : ℤ)),
        mem_lPoly_one_add_snd hle⟩ : lPoly a b) = u := by
      apply Subtype.ext
      ext <;> dsimp <;> omega
    rwa [heq] at hr

/-- Every `lPoly a b` is an $(a + b + 1)$-omino. -/
lemma isNOmino_lPoly (a b : ℕ) : IsNOmino (a + b + 1) (lPoly a b) :=
  ⟨isPolyomino_lPoly a b, card_lPoly a b⟩

/-- `lPoly a b` fits inside the $(a + b + 1) \times (a + b + 1)$ square board. -/
lemma lPoly_subset_squareBoardFinset (a b : ℕ) :
    lPoly a b ⊆ squareBoardFinset (a + b + 1) := by
  intro v hv
  rw [mem_lPoly] at hv
  rw [mem_squareBoardFinset]
  omega

/-- `lPoly a b` fits on its canonical $|L_{a,b}| \times |L_{a,b}|$ square board. -/
lemma lPoly_subset_board (a b : ℕ) :
    lPoly a b ⊆ squareBoardFinset (lPoly a b).card := by
  rw [card_lPoly]
  exact lPoly_subset_squareBoardFinset a b

/-- Every $L$-polyomino has clumsy fixed packing number at least $1$. -/
lemma one_le_cpFixed_lPoly (a b : ℕ) : 1 ≤ cpFixed (lPoly a b) :=
  one_le_cpFixed_of_fits (lPoly_subset_board a b)

/-- Every $L$-polyomino has clumsy free packing number at least $1$. -/
lemma one_le_cpFree_lPoly (a b : ℕ) : 1 ≤ cpFree (lPoly a b) :=
  one_le_cpFree_of_fits (lPoly_subset_board a b)

end LPolyDef

/-! ### Rotations and anchored placements -/

section LRotations

/-- Explicit $90^\circ$ clockwise rotation $LR_{a,b}$ of $L_{a,b}$, anchored at $(b + 1, 1)$. -/
def lRot1 (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 ((b : ℤ) + 1) ×ˢ {1}) ∪ ({(b : ℤ) + 1} ×ˢ Finset.Icc 1 ((a : ℤ) + 1))

/-- Definitional unfolding of `lRot1`. -/
lemma lRot1_def (a b : ℕ) :
    lRot1 a b =
      (Finset.Icc 1 ((b : ℤ) + 1) ×ˢ {1}) ∪ ({(b : ℤ) + 1} ×ˢ Finset.Icc 1 ((a : ℤ) + 1)) := rfl

/-- Explicit $180^\circ$ clockwise rotation $LR^2_{a,b}$ of $L_{a,b}$, anchored at
$(a + 1, b + 1)$. -/
def lRot2 (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 ((a : ℤ) + 1) ×ˢ {(b : ℤ) + 1}) ∪
    ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 ((b : ℤ) + 1))

/-- Definitional unfolding of `lRot2`. -/
lemma lRot2_def (a b : ℕ) :
    lRot2 a b =
      (Finset.Icc 1 ((a : ℤ) + 1) ×ˢ {(b : ℤ) + 1}) ∪
        ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 ((b : ℤ) + 1)) := rfl

/-- Explicit $270^\circ$ clockwise rotation $LR^3_{a,b}$ of $L_{a,b}$, anchored at
$(1, a + 1)$. -/
def lRot3 (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 ((b : ℤ) + 1) ×ˢ {(a : ℤ) + 1}) ∪ ({1} ×ˢ Finset.Icc 1 ((a : ℤ) + 1))

/-- Definitional unfolding of `lRot3`. -/
lemma lRot3_def (a b : ℕ) :
    lRot3 a b =
      (Finset.Icc 1 ((b : ℤ) + 1) ×ˢ {(a : ℤ) + 1}) ∪ ({1} ×ˢ Finset.Icc 1 ((a : ℤ) + 1)) := rfl

/-- Membership characterization for `lRot1`. -/
@[simp, grind =] lemma mem_lRot1 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ lRot1 a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ (b : ℤ) + 1 ∧ v.2 = 1) ∨
        (v.1 = (b : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (a : ℤ) + 1) := by
  simp only [lRot1_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- Membership characterization for `lRot2`. -/
@[simp, grind =] lemma mem_lRot2 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ lRot2 a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ (a : ℤ) + 1 ∧ v.2 = (b : ℤ) + 1) ∨
        (v.1 = (a : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (b : ℤ) + 1) := by
  simp only [lRot2_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- Membership characterization for `lRot3`. -/
@[simp, grind =] lemma mem_lRot3 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ lRot3 a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ (b : ℤ) + 1 ∧ v.2 = (a : ℤ) + 1) ∨
        (v.1 = 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (a : ℤ) + 1) := by
  simp only [lRot3_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- `lRot1 a b` equals `rotatePolyomino (lPoly a b) 1` shifted by $(b + 2, 0)$. -/
lemma lRot1_eq_shift_rotate (a b : ℕ) :
    lRot1 a b = shiftPolyomino (rotatePolyomino (lPoly a b) 1) ((b : ℤ) + 2) 0 := by
  ext v
  simp only [mem_lRot1, mem_shiftPolyomino, mem_rotatePolyomino_one, mem_lPoly]
  omega

/-- `lRot2 a b` equals `rotatePolyomino (lPoly a b) 2` shifted by $(a + 2, b + 2)$. -/
lemma lRot2_eq_shift_rotate (a b : ℕ) :
    lRot2 a b = shiftPolyomino (rotatePolyomino (lPoly a b) 2) ((a : ℤ) + 2) ((b : ℤ) + 2) := by
  ext v
  simp only [mem_lRot2, mem_shiftPolyomino, mem_rotatePolyomino_two, mem_lPoly]
  omega

/-- `lRot3 a b` equals `rotatePolyomino (lPoly a b) 3` shifted by $(0, a + 2)$. -/
lemma lRot3_eq_shift_rotate (a b : ℕ) :
    lRot3 a b = shiftPolyomino (rotatePolyomino (lPoly a b) 3) 0 ((a : ℤ) + 2) := by
  ext v
  simp only [mem_lRot3, mem_shiftPolyomino, mem_rotatePolyomino_three, mem_lPoly]
  omega

/-- `lRot1 a b` is fixed equivalent to `rotatePolyomino (lPoly a b) 1`. -/
lemma fixedEquiv_rotate_one_lRot1 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (lPoly a b) 1) (lRot1 a b) :=
  ⟨(b : ℤ) + 2, 0, lRot1_eq_shift_rotate a b⟩

/-- `lRot2 a b` is fixed equivalent to `rotatePolyomino (lPoly a b) 2`. -/
lemma fixedEquiv_rotate_two_lRot2 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (lPoly a b) 2) (lRot2 a b) :=
  ⟨(a : ℤ) + 2, (b : ℤ) + 2, lRot2_eq_shift_rotate a b⟩

/-- `lRot3 a b` is fixed equivalent to `rotatePolyomino (lPoly a b) 3`. -/
lemma fixedEquiv_rotate_three_lRot3 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (lPoly a b) 3) (lRot3 a b) :=
  ⟨0, (a : ℤ) + 2, lRot3_eq_shift_rotate a b⟩

/-- `lRot1 a b` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot1 (a b : ℕ) : FreeEquiv (lPoly a b) (lRot1 a b) :=
  ⟨1, (b : ℤ) + 2, 0, lRot1_eq_shift_rotate a b⟩

/-- `lRot2 a b` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot2 (a b : ℕ) : FreeEquiv (lPoly a b) (lRot2 a b) :=
  ⟨2, (a : ℤ) + 2, (b : ℤ) + 2, lRot2_eq_shift_rotate a b⟩

/-- `lRot3 a b` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot3 (a b : ℕ) : FreeEquiv (lPoly a b) (lRot3 a b) :=
  ⟨3, 0, (a : ℤ) + 2, lRot3_eq_shift_rotate a b⟩

/-- `lRot1 a b` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot1 (a b : ℕ) : (lRot1 a b).card = a + b + 1 := by
  rw [lRot1_eq_shift_rotate, card_shiftPolyomino, card_rotatePolyomino, card_lPoly]

/-- `lRot2 a b` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot2 (a b : ℕ) : (lRot2 a b).card = a + b + 1 := by
  rw [lRot2_eq_shift_rotate, card_shiftPolyomino, card_rotatePolyomino, card_lPoly]

/-- `lRot3 a b` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot3 (a b : ℕ) : (lRot3 a b).card = a + b + 1 := by
  rw [lRot3_eq_shift_rotate, card_shiftPolyomino, card_rotatePolyomino, card_lPoly]

/-- `lRot1 a b` is an $(a + b + 1)$-omino. -/
lemma isNOmino_lRot1 (a b : ℕ) : IsNOmino (a + b + 1) (lRot1 a b) :=
  (freeEquiv_lRot1 a b).isNOmino_iff.mpr (isNOmino_lPoly a b)

/-- `lRot2 a b` is an $(a + b + 1)$-omino. -/
lemma isNOmino_lRot2 (a b : ℕ) : IsNOmino (a + b + 1) (lRot2 a b) :=
  (freeEquiv_lRot2 a b).isNOmino_iff.mpr (isNOmino_lPoly a b)

/-- `lRot3 a b` is an $(a + b + 1)$-omino. -/
lemma isNOmino_lRot3 (a b : ℕ) : IsNOmino (a + b + 1) (lRot3 a b) :=
  (freeEquiv_lRot3 a b).isNOmino_iff.mpr (isNOmino_lPoly a b)

/-- Unrotated copy of $L_{a,b}$ with anchor placed at cell $(x, y)$. -/
def lPolyAt (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (lPoly a b) (x - 1) (y - 1)

/-- Definitional unfolding of `lPolyAt`. -/
lemma lPolyAt_def (a b : ℕ) (x y : ℤ) :
    lPolyAt a b x y = shiftPolyomino (lPoly a b) (x - 1) (y - 1) := rfl

/-- $90^\circ$ clockwise copy $LR_{a,b}$ with anchor placed at cell $(x, y)$. -/
def lRot1At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (lRot1 a b) (x - ((b : ℤ) + 1)) (y - 1)

/-- Definitional unfolding of `lRot1At`. -/
lemma lRot1At_def (a b : ℕ) (x y : ℤ) :
    lRot1At a b x y = shiftPolyomino (lRot1 a b) (x - ((b : ℤ) + 1)) (y - 1) := rfl

/-- $180^\circ$ clockwise copy $LR^2_{a,b}$ with anchor placed at cell $(x, y)$. -/
def lRot2At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (lRot2 a b) (x - ((a : ℤ) + 1)) (y - ((b : ℤ) + 1))

/-- Definitional unfolding of `lRot2At`. -/
lemma lRot2At_def (a b : ℕ) (x y : ℤ) :
    lRot2At a b x y = shiftPolyomino (lRot2 a b) (x - ((a : ℤ) + 1)) (y - ((b : ℤ) + 1)) := rfl

/-- $270^\circ$ clockwise copy $LR^3_{a,b}$ with anchor placed at cell $(x, y)$. -/
def lRot3At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (lRot3 a b) (x - 1) (y - ((a : ℤ) + 1))

/-- Definitional unfolding of `lRot3At`. -/
lemma lRot3At_def (a b : ℕ) (x y : ℤ) :
    lRot3At a b x y = shiftPolyomino (lRot3 a b) (x - 1) (y - ((a : ℤ) + 1)) := rfl

/-- Membership characterization for `lPolyAt`. -/
@[simp, grind =] lemma mem_lPolyAt {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ lPolyAt a b x y ↔
      (x ≤ v.1 ∧ v.1 ≤ x + (a : ℤ) ∧ v.2 = y) ∨
        (v.1 = x ∧ y ≤ v.2 ∧ v.2 ≤ y + (b : ℤ)) := by
  simp only [lPolyAt_def, mem_shiftPolyomino, mem_lPoly]
  omega

/-- Membership characterization for `lRot1At`. -/
@[simp, grind =] lemma mem_lRot1At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ lRot1At a b x y ↔
      (x - (b : ℤ) ≤ v.1 ∧ v.1 ≤ x ∧ v.2 = y) ∨
        (v.1 = x ∧ y ≤ v.2 ∧ v.2 ≤ y + (a : ℤ)) := by
  simp only [lRot1At_def, mem_shiftPolyomino, mem_lRot1]
  omega

/-- Membership characterization for `lRot2At`. -/
@[simp, grind =] lemma mem_lRot2At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ lRot2At a b x y ↔
      (x - (a : ℤ) ≤ v.1 ∧ v.1 ≤ x ∧ v.2 = y) ∨
        (v.1 = x ∧ y - (b : ℤ) ≤ v.2 ∧ v.2 ≤ y) := by
  simp only [lRot2At_def, mem_shiftPolyomino, mem_lRot2]
  omega

/-- Membership characterization for `lRot3At`. -/
@[simp, grind =] lemma mem_lRot3At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ lRot3At a b x y ↔
      (x ≤ v.1 ∧ v.1 ≤ x + (b : ℤ) ∧ v.2 = y) ∨
        (v.1 = x ∧ y - (a : ℤ) ≤ v.2 ∧ v.2 ≤ y) := by
  simp only [lRot3At_def, mem_shiftPolyomino, mem_lRot3]
  omega

/-- Every `lPolyAt a b x y` is nonempty (containing its anchor `(x, y)`). -/
@[simp] lemma lPolyAt_nonempty (a b : ℕ) (x y : ℤ) : (lPolyAt a b x y).Nonempty :=
  ⟨(x, y), mem_lPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)⟩

/-- Every `lRot1At a b x y` is nonempty (containing its anchor `(x, y)`). -/
@[simp] lemma lRot1At_nonempty (a b : ℕ) (x y : ℤ) : (lRot1At a b x y).Nonempty :=
  ⟨(x, y), mem_lRot1At.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)⟩

/-- Every `lRot2At a b x y` is nonempty (containing its anchor `(x, y)`). -/
@[simp] lemma lRot2At_nonempty (a b : ℕ) (x y : ℤ) : (lRot2At a b x y).Nonempty :=
  ⟨(x, y), mem_lRot2At.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)⟩

/-- Every `lRot3At a b x y` is nonempty (containing its anchor `(x, y)`). -/
@[simp] lemma lRot3At_nonempty (a b : ℕ) (x y : ℤ) : (lRot3At a b x y).Nonempty :=
  ⟨(x, y), mem_lRot3At.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)⟩

/-- Every `lPolyAt a b x y` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lPolyAt (a b : ℕ) (x y : ℤ) :
    (lPolyAt a b x y).card = a + b + 1 := by
  rw [lPolyAt_def, card_shiftPolyomino, card_lPoly]

/-- Every `lRot1At a b x y` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot1At (a b : ℕ) (x y : ℤ) :
    (lRot1At a b x y).card = a + b + 1 := by
  rw [lRot1At_def, card_shiftPolyomino, card_lRot1]

/-- Every `lRot2At a b x y` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot2At (a b : ℕ) (x y : ℤ) :
    (lRot2At a b x y).card = a + b + 1 := by
  rw [lRot2At_def, card_shiftPolyomino, card_lRot2]

/-- Every `lRot3At a b x y` has cardinality $a + b + 1$. -/
@[simp, grind =] lemma card_lRot3At (a b : ℕ) (x y : ℤ) :
    (lRot3At a b x y).card = a + b + 1 := by
  rw [lRot3At_def, card_shiftPolyomino, card_lRot3]

/-- Every `lPolyAt a b x y` is fixed equivalent to `lPoly a b`. -/
lemma fixedEquiv_lPolyAt (a b : ℕ) (x y : ℤ) : FixedEquiv (lPoly a b) (lPolyAt a b x y) :=
  ⟨x - 1, y - 1, rfl⟩

/-- Every `lPolyAt a b x y` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lPolyAt (a b : ℕ) (x y : ℤ) : FreeEquiv (lPoly a b) (lPolyAt a b x y) :=
  (fixedEquiv_lPolyAt a b x y).freeEquiv

/-- Every `lRot1At a b x y` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot1At (a b : ℕ) (x y : ℤ) : FreeEquiv (lPoly a b) (lRot1At a b x y) :=
  (freeEquiv_lRot1 a b).trans (FixedEquiv.freeEquiv ⟨x - ((b : ℤ) + 1), y - 1, rfl⟩)

/-- Every `lRot2At a b x y` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot2At (a b : ℕ) (x y : ℤ) : FreeEquiv (lPoly a b) (lRot2At a b x y) :=
  (freeEquiv_lRot2 a b).trans (FixedEquiv.freeEquiv ⟨x - ((a : ℤ) + 1), y - ((b : ℤ) + 1), rfl⟩)

/-- Every `lRot3At a b x y` is free equivalent to `lPoly a b`. -/
lemma freeEquiv_lRot3At (a b : ℕ) (x y : ℤ) : FreeEquiv (lPoly a b) (lRot3At a b x y) :=
  (freeEquiv_lRot3 a b).trans (FixedEquiv.freeEquiv ⟨x - 1, y - ((a : ℤ) + 1), rfl⟩)

/-- `lPolyAt a b x y` fits inside `squareBoardFinset n` iff $1 \le x$, $x + a \le n$,
$1 \le y$, and $y + b \le n$. -/
lemma lPolyAt_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    lPolyAt a b x y ⊆ squareBoardFinset n ↔
      1 ≤ x ∧ x + (a : ℤ) ≤ (n : ℤ) ∧ 1 ≤ y ∧ y + (b : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro h
    have h1 := mem_squareBoardFinset.mp
      (h (mem_lPolyAt (v := (x, y)).mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have h2 := mem_squareBoardFinset.mp
      (h (mem_lPolyAt (v := (x + a, y)).mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    have h3 := mem_squareBoardFinset.mp
      (h (mem_lPolyAt (v := (x, y + b)).mpr (Or.inr ⟨rfl, by omega, le_rfl⟩)))
    omega
  · intro h v hv
    rw [mem_lPolyAt] at hv
    rw [mem_squareBoardFinset]
    omega

/-- `lRot1At a b x y` fits inside `squareBoardFinset n` iff $b + 1 \le x \le n$ and
$1 \le y$, $y + a \le n$. -/
lemma lRot1At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    lRot1At a b x y ⊆ squareBoardFinset n ↔
      (b : ℤ) + 1 ≤ x ∧ x ≤ (n : ℤ) ∧ 1 ≤ y ∧ y + (a : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro h
    have h1 := mem_squareBoardFinset.mp
      (h (mem_lRot1At (v := (x - b, y)).mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have h2 := mem_squareBoardFinset.mp
      (h (mem_lRot1At (v := (x, y)).mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    have h3 := mem_squareBoardFinset.mp
      (h (mem_lRot1At (v := (x, y + a)).mpr (Or.inr ⟨rfl, by omega, le_rfl⟩)))
    omega
  · intro h v hv
    rw [mem_lRot1At] at hv
    rw [mem_squareBoardFinset]
    omega

/-- `lRot2At a b x y` fits inside `squareBoardFinset n` iff $a + 1 \le x \le n$ and
$b + 1 \le y \le n$. -/
lemma lRot2At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    lRot2At a b x y ⊆ squareBoardFinset n ↔
      (a : ℤ) + 1 ≤ x ∧ x ≤ (n : ℤ) ∧ (b : ℤ) + 1 ≤ y ∧ y ≤ (n : ℤ) := by
  constructor
  · intro h
    have h1 := mem_squareBoardFinset.mp
      (h (mem_lRot2At (v := (x - a, y)).mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have h2 := mem_squareBoardFinset.mp
      (h (mem_lRot2At (v := (x, y)).mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    have h3 := mem_squareBoardFinset.mp
      (h (mem_lRot2At (v := (x, y - b)).mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)))
    omega
  · intro h v hv
    rw [mem_lRot2At] at hv
    rw [mem_squareBoardFinset]
    omega

/-- `lRot3At a b x y` fits inside `squareBoardFinset n` iff $1 \le x$, $x + b \le n$, and
$a + 1 \le y \le n$. -/
lemma lRot3At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    lRot3At a b x y ⊆ squareBoardFinset n ↔
      1 ≤ x ∧ x + (b : ℤ) ≤ (n : ℤ) ∧ (a : ℤ) + 1 ≤ y ∧ y ≤ (n : ℤ) := by
  constructor
  · intro h
    have h1 := mem_squareBoardFinset.mp
      (h (mem_lRot3At (v := (x, y)).mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have h2 := mem_squareBoardFinset.mp
      (h (mem_lRot3At (v := (x + b, y)).mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    have h3 := mem_squareBoardFinset.mp
      (h (mem_lRot3At (v := (x, y - a)).mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)))
    omega
  · intro h v hv
    rw [mem_lRot3At] at hv
    rw [mem_squareBoardFinset]
    omega

/-- Classification of fixed-equivalent copies of $L_{a,b}$ as anchored shifts `lPolyAt`. -/
lemma fixedEquiv_lPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (lPoly a b) Q ↔ ∃ x y : ℤ, Q = lPolyAt a b x y := by
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨c + 1, d + 1, ?_⟩
    rw [lPolyAt_def]
    congr 1 <;> omega
  · rintro ⟨x, y, rfl⟩
    exact fixedEquiv_lPolyAt a b x y

/-- Classification of free-equivalent copies of $L_{a,b}$ across all four $90^\circ$ rotations
and integer anchor coordinates. -/
lemma freeEquiv_lPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (lPoly a b) Q ↔
      ∃ x y : ℤ,
        Q = lPolyAt a b x y ∨ Q = lRot1At a b x y ∨ Q = lRot2At a b x y ∨ Q = lRot3At a b x y := by
  constructor
  · intro hQ
    obtain ⟨m, hm, c, d, rfl⟩ := freeEquiv_iff_exists_fin_four.mp hQ
    rcases m with _ | _ | _ | _ | m
    · refine ⟨c + 1, d + 1, Or.inl ?_⟩
      rw [rotatePolyomino_zero, lPolyAt_def]
      congr 1 <;> omega
    · refine ⟨c - 1, d + 1, Or.inr (Or.inl ?_)⟩
      rw [lRot1At_def, lRot1_eq_shift_rotate, shiftPolyomino_add]
      congr 1 <;> omega
    · refine ⟨c - 1, d - 1, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [lRot2At_def, lRot2_eq_shift_rotate, shiftPolyomino_add]
      congr 1 <;> omega
    · refine ⟨c + 1, d - 1, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [lRot3At_def, lRot3_eq_shift_rotate, shiftPolyomino_add]
      congr 1 <;> omega
    · exfalso; omega
  · rintro ⟨x, y, rfl | rfl | rfl | rfl⟩
    · exact freeEquiv_lPolyAt a b x y
    · exact freeEquiv_lRot1At a b x y
    · exact freeEquiv_lRot2At a b x y
    · exact freeEquiv_lRot3At a b x y

private lemma isValidArrangement_insert {B : Finset (ℤ × ℤ)} {ℙ : Finset (Finset (ℤ × ℤ))}
    {Q : Finset (ℤ × ℤ)} (hℙ : IsValidArrangement B ℙ) (hQB : Q ⊆ B)
    (hdisj : ∀ R ∈ ℙ, Disjoint Q R) : IsValidArrangement B (insert Q ℙ) := by
  classical
  by_cases hQ : Q ∈ ℙ
  · rwa [Finset.insert_eq_of_mem hQ]
  · exact (isValidArrangement_insert_of_notMem hQ).mpr ⟨hℙ, hQB, hdisj⟩

end LRotations

/-! ### Fixed packing of L polyominoes -/

section LFixedPacking

/-- Explicit $1$-piece fixed packing of $L_{a,a}$ on the $(2a + 1) \times (2a + 1)$ board,
with anchor at $(a + 1, 1)$. -/
theorem isFixedPacking_lPoly_diag (a : ℕ) :
    IsFixedPacking (squareBoardFinset (lPoly a a).card) (lPoly a a)
      {lPolyAt a a ((a : ℤ) + 1) 1} := by
  rw [isFixedPacking_iff_of_nonempty (lPoly_nonempty a a)]
  have hfit : lPolyAt a a ((a : ℤ) + 1) 1 ⊆ squareBoardFinset (lPoly a a).card := by
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton.mp hQ]
    exact fixedEquiv_lPolyAt a a ((a : ℤ) + 1) 1
  · exact (isValidArrangement_singleton _ _).mpr hfit
  · intro Q hPQ hQB
    obtain ⟨x, y, rfl⟩ := fixedEquiv_lPoly_iff.mp hPQ
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly] at hQB
    refine ⟨lPolyAt a a ((a : ℤ) + 1) 1, Finset.mem_singleton_self _, ?_⟩
    rw [Finset.not_disjoint_iff]
    refine ⟨((a : ℤ) + 1, y), ?_, ?_⟩
    · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- For every $a \in \mathbb{N}$ (and in particular $a \ge 1$), the clumsy fixed packing number
of $L_{a,a}$ is $1$. -/
theorem cpFixed_lPoly_diag (a : ℕ) : cpFixed (lPoly a a) = 1 := by
  have hle : cpFixed (lPoly a a) ≤ 1 := by
    simpa [Finset.card_singleton] using cpFixed_le_of_isFixedPacking (isFixedPacking_lPoly_diag a)
  have hge : 1 ≤ cpFixed (lPoly a a) := one_le_cpFixed_lPoly a a
  omega

/-- For $a = 1$ and every $b \in \mathbb{N}$ (in particular $b \ge 1$), every triple of adjacent
columns in a fixed packing of $L_{1,b}$ must contain an anchor, so
$\lfloor b / 3 \rfloor \le cp^{fix}(L_{1,b})$. -/
theorem div_three_le_cpFixed_lPoly_one (b : ℕ) :
    b / 3 ≤ cpFixed (lPoly 1 b) := by
  classical
  refine le_cpFixed_of_forall fun ℙ hℙ ↦ ?_
  rw [card_lPoly] at hℙ
  let blockOf : Finset (ℤ × ℤ) → ℕ := fun Q ↦
    if hQ : Q.Nonempty then ((Q.image Prod.fst).min' (hQ.image Prod.fst) - 1).toNat / 3 else 0
  have hsub : Finset.range (b / 3) ⊆ ℙ.image blockOf := by
    intro k hk
    rw [Finset.mem_range] at hk
    let P₀ : Finset (ℤ × ℤ) := lPolyAt 1 b (3 * (k : ℤ) + 2) 1
    have hP₀_fix : FixedEquiv (lPoly 1 b) P₀ := fixedEquiv_lPolyAt 1 b (3 * (k : ℤ) + 2) 1
    have hP₀_fit : P₀ ⊆ squareBoardFinset (1 + b + 1) := by
      rw [lPolyAt_subset_squareBoardFinset_iff]
      omega
    obtain ⟨Q, hQmem, hQhit⟩ :=
      ((isFixedPacking_iff_of_nonempty (lPoly_nonempty 1 b) ℙ).mp hℙ).2.2 P₀ hP₀_fix hP₀_fit
    obtain ⟨x, y, hQeq⟩ := fixedEquiv_lPoly_iff.mp (hℙ.1 Q hQmem)
    have hQfit : Q ⊆ squareBoardFinset (1 + b + 1) := hℙ.2.1.1 Q hQmem
    rw [hQeq, lPolyAt_subset_squareBoardFinset_iff] at hQfit
    rw [Finset.not_disjoint_iff] at hQhit
    obtain ⟨v, hvP₀, hvQ⟩ := hQhit
    rw [hQeq, mem_lPolyAt] at hvQ
    simp only [P₀, mem_lPolyAt] at hvP₀
    have hx_band : 3 * (k : ℤ) + 1 ≤ x ∧ x ≤ 3 * (k : ℤ) + 3 := by omega
    have hmin : (Q.image Prod.fst).min' ((hℙ.1 Q hQmem).nonempty_iff.mpr
        (lPoly_nonempty 1 b) |>.image Prod.fst) = x := by
      apply le_antisymm
      · exact Finset.min'_le _ x (Finset.mem_image.mpr ⟨(x, y),
          by rw [hQeq]; exact mem_lPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩), rfl⟩)
      · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
        obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hz
        rw [hQeq, mem_lPolyAt] at huQ
        omega
    refine Finset.mem_image.mpr ⟨Q, hQmem, ?_⟩
    have hQne : Q.Nonempty := (hℙ.1 Q hQmem).nonempty_iff.mpr (lPoly_nonempty 1 b)
    simp only [blockOf]
    split_ifs
    rw [hmin]
    omega
  calc b / 3 = (Finset.range (b / 3)).card := (Finset.card_range _).symm
    _ ≤ (ℙ.image blockOf).card := Finset.card_le_card hsub
    _ ≤ ℙ.card := Finset.card_image_le

end LFixedPacking

/-! ### Free packing lower bound (`lem:freeL2`) -/

section LFreeLowerBound

/-- For every $L$-polyomino $L_{a,b}$ with $1 \le a \le b$, we have $2 \le cp^{free}(L_{a,b})$. -/
theorem two_le_cpFree_lPoly {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    2 ≤ cpFree (lPoly a b) := by
  refine le_cpFree_of_forall fun ℙ hℙ ↦ ?_
  by_contra! hlt
  have hne : ℙ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    exact hℙ.2.2 (lPoly a b) (FreeEquiv.refl _) (Finset.notMem_empty _)
      ((isValidArrangement_singleton _ _).mpr (lPoly_subset_board a b))
  obtain ⟨ℙ', hℙ', hcard', c, d, hmem'⟩ :=
    exists_unrotated_freePacking_of_nonempty hℙ hne
  have hcard1 : ℙ'.card = 1 := by
    have hpos : 1 ≤ ℙ.card := Finset.card_pos.mpr hne
    omega
  rw [Finset.card_eq_one] at hcard1
  obtain ⟨P₀, hP₀_eq⟩ := hcard1
  subst hP₀_eq
  rw [Finset.mem_singleton] at hmem'
  subst hmem'
  let x : ℤ := c + 1
  let y : ℤ := d + 1
  have hP₀ : shiftPolyomino (lPoly a b) c d = lPolyAt a b x y := by
    rw [lPolyAt_def]
    congr 1 <;> omega
  rw [hP₀] at hℙ'
  have hfit : lPolyAt a b x y ⊆ squareBoardFinset (a + b + 1) := by
    have hsub := hℙ'.2.1.1 (lPolyAt a b x y) (Finset.mem_singleton_self _)
    rwa [card_lPoly] at hsub
  rw [lPolyAt_subset_squareBoardFinset_iff] at hfit
  have hcov := ((isFreePacking_iff_of_nonempty (lPoly_nonempty a b)
    {lPolyAt a b x y}).mp hℙ').2.2
  rw [card_lPoly] at hcov
  by_cases hy1 : y = 1
  · let Q := lRot2At a b (x + (a : ℤ)) ((b : ℤ) + 2)
    have hQ_fit : Q ⊆ squareBoardFinset (a + b + 1) := by
      rw [lRot2At_subset_squareBoardFinset_iff]
      omega
    obtain ⟨R, hRmem, hRhit⟩ := hcov Q (freeEquiv_lRot2At a b _ _) hQ_fit
    rw [Finset.mem_singleton.mp hRmem, Finset.not_disjoint_iff] at hRhit
    obtain ⟨v, hvQ, hvP⟩ := hRhit
    simp only [Q, mem_lRot2At, mem_lPolyAt] at hvQ hvP
    omega
  · by_cases hx1 : x = 1
    · let Q := lRot2At a b ((a : ℤ) + 2) (y + (b : ℤ))
      have hQ_fit : Q ⊆ squareBoardFinset (a + b + 1) := by
        rw [lRot2At_subset_squareBoardFinset_iff]
        omega
      obtain ⟨R, hRmem, hRhit⟩ := hcov Q (freeEquiv_lRot2At a b _ _) hQ_fit
      rw [Finset.mem_singleton.mp hRmem, Finset.not_disjoint_iff] at hRhit
      obtain ⟨v, hvQ, hvP⟩ := hRhit
      simp only [Q, mem_lRot2At, mem_lPolyAt] at hvQ hvP
      omega
    · let Q := lPolyAt a b (x - 1) (y - 1)
      have hQ_fit : Q ⊆ squareBoardFinset (a + b + 1) := by
        rw [lPolyAt_subset_squareBoardFinset_iff]
        omega
      obtain ⟨R, hRmem, hRhit⟩ := hcov Q (freeEquiv_lPolyAt a b _ _) hQ_fit
      rw [Finset.mem_singleton.mp hRmem, Finset.not_disjoint_iff] at hRhit
      obtain ⟨v, hvQ, hvP⟩ := hRhit
      simp only [Q, mem_lPolyAt] at hvQ hvP
      omega

end LFreeLowerBound

/-! ### Free packing of `L_{a,a}` (`thm:free L polyominoes a=b`) -/

section LFreeDiag

/-- Explicit $2$-piece free packing of $L_{a,a}$ on the $(2a + 1) \times (2a + 1)$ board for
$a \ge 1$, using anchors $(a + 1, a + 1)$ and $(a, 1)$. -/
theorem isFreePacking_lPoly_diag {a : ℕ} (ha : 1 ≤ a) :
    IsFreePacking (squareBoardFinset (lPoly a a).card) (lPoly a a)
      {lPolyAt a a ((a : ℤ) + 1) ((a : ℤ) + 1), lPolyAt a a (a : ℤ) 1} := by
  let P₁ := lPolyAt a a ((a : ℤ) + 1) ((a : ℤ) + 1)
  let P₂ := lPolyAt a a (a : ℤ) 1
  rw [isFreePacking_iff_of_nonempty (lPoly_nonempty a a)]
  have hP₁_fit : P₁ ⊆ squareBoardFinset (lPoly a a).card := by
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly]
    omega
  have hP₂_fit : P₂ ⊆ squareBoardFinset (lPoly a a).card := by
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly]
    omega
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [P₁, P₂, mem_lPolyAt] at hv₁ hv₂
    omega
  have hval : IsValidArrangement (squareBoardFinset (lPoly a a).card) {P₁, P₂} :=
    isValidArrangement_insert ((isValidArrangement_singleton _ _).mpr hP₂_fit) hP₁_fit fun R hR ↦
      by rw [Finset.mem_singleton.mp hR]; exact hdisj
  refine ⟨?_, hval, ?_⟩
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · exact freeEquiv_lPolyAt a a _ _
    · rw [Finset.mem_singleton.mp hQ']
      exact freeEquiv_lPolyAt a a _ _
  · intro Q hPQ hQB
    rw [card_lPoly] at hQB
    obtain ⟨x, y, hQeq⟩ := freeEquiv_lPoly_iff.mp hPQ
    rcases hQeq with rfl | rfl | rfl | rfl
    · rw [lPolyAt_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x ≤ (a : ℤ)
      · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.not_disjoint_iff.mpr ⟨((a : ℤ), y), ?_, ?_⟩⟩
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · refine ⟨P₁, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨((a : ℤ) + 1, (a : ℤ) + 1), ?_, ?_⟩⟩
        · exact mem_lPolyAt.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
        · exact mem_lPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)
    · rw [lRot1At_subset_squareBoardFinset_iff] at hQB
      by_cases hy : y = 1
      · by_cases hx : x ≤ 2 * (a : ℤ)
        · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.not_disjoint_iff.mpr ⟨(x, 1), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, le_rfl, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₁, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(x, (a : ℤ) + 1), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · refine ⟨P₁, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨(x, (a : ℤ) + 1), ?_, ?_⟩⟩
        · exact mem_lRot1At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot2At_subset_squareBoardFinset_iff] at hQB
      refine ⟨P₁, Finset.mem_insert_self _ _,
        Finset.not_disjoint_iff.mpr ⟨(x, (a : ℤ) + 1), ?_, ?_⟩⟩
      · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot3At_subset_squareBoardFinset_iff] at hQB
      refine ⟨P₁, Finset.mem_insert_self _ _,
        Finset.not_disjoint_iff.mpr ⟨((a : ℤ) + 1, y), ?_, ?_⟩⟩
      · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- For every $a \ge 1$, the clumsy free packing number of $L_{a,a}$ is $2$. -/
theorem cpFree_lPoly_diag {a : ℕ} (ha : 1 ≤ a) : cpFree (lPoly a a) = 2 := by
  have hge : 2 ≤ cpFree (lPoly a a) := two_le_cpFree_lPoly ha le_rfl
  have hle : cpFree (lPoly a a) ≤ 2 := by
    have hpack := cpFree_le_of_isFreePacking (isFreePacking_lPoly_diag ha)
    exact hpack.trans ((Finset.card_insert_le _ _).trans (by simp))
  omega

end LFreeDiag

/-! ### Free packing bounds (`col:free L polyominoes a=1` and `thm:free L polyominoes`) -/

section LFreeBounds

/-- Explicit $4$-piece pinwheel free packing of $L_{1,b}$ on the $(b + 2) \times (b + 2)$ board
for $b \ge 2$. -/
theorem isFreePacking_lPoly_one {b : ℕ} (hb : 2 ≤ b) :
    IsFreePacking (squareBoardFinset (lPoly 1 b).card) (lPoly 1 b)
      {lPolyAt 1 b 1 2, lRot1At 1 b ((b : ℤ) + 1) 1,
        lRot2At 1 b ((b : ℤ) + 2) ((b : ℤ) + 1), lRot3At 1 b 2 ((b : ℤ) + 2)} := by
  let P₀ := lPolyAt 1 b 1 2
  let P₁ := lRot1At 1 b ((b : ℤ) + 1) 1
  let P₂ := lRot2At 1 b ((b : ℤ) + 2) ((b : ℤ) + 1)
  let P₃ := lRot3At 1 b 2 ((b : ℤ) + 2)
  rw [isFreePacking_iff_of_nonempty (lPoly_nonempty 1 b)]
  have h0_fit : P₀ ⊆ squareBoardFinset (lPoly 1 b).card := by
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h1_fit : P₁ ⊆ squareBoardFinset (lPoly 1 b).card := by
    rw [lRot1At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h2_fit : P₂ ⊆ squareBoardFinset (lPoly 1 b).card := by
    rw [lRot2At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h3_fit : P₃ ⊆ squareBoardFinset (lPoly 1 b).card := by
    rw [lRot3At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h01 : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₁
    simp only [P₀, P₁, mem_lPolyAt, mem_lRot1At] at hv₀ hv₁; omega
  have h02 : Disjoint P₀ P₂ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₂
    simp only [P₀, P₂, mem_lPolyAt, mem_lRot2At] at hv₀ hv₂; omega
  have h03 : Disjoint P₀ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₃
    simp only [P₀, P₃, mem_lPolyAt, mem_lRot3At] at hv₀ hv₃; omega
  have h12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [P₁, P₂, mem_lRot1At, mem_lRot2At] at hv₁ hv₂; omega
  have h13 : Disjoint P₁ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₃
    simp only [P₁, P₃, mem_lRot1At, mem_lRot3At] at hv₁ hv₃; omega
  have h23 : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₃
    simp only [P₂, P₃, mem_lRot2At, mem_lRot3At] at hv₂ hv₃; omega
  have hval : IsValidArrangement (squareBoardFinset (lPoly 1 b).card) {P₀, P₁, P₂, P₃} := by
    refine isValidArrangement_insert (isValidArrangement_insert (isValidArrangement_insert
      ((isValidArrangement_singleton _ _).mpr h3_fit) h2_fit ?_) h1_fit ?_) h0_fit ?_
    · intro R hR; rw [Finset.mem_singleton.mp hR]; exact h23
    · intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact h12
      · rw [Finset.mem_singleton.mp hR']; exact h13
    · intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact h01
      · exact h02
      · exact h03
  refine ⟨?_, hval, ?_⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact freeEquiv_lPolyAt 1 b _ _
    · exact freeEquiv_lRot1At 1 b _ _
    · exact freeEquiv_lRot2At 1 b _ _
    · exact freeEquiv_lRot3At 1 b _ _
  · intro Q hPQ hQB
    rw [card_lPoly] at hQB
    obtain ⟨x, y, hQeq⟩ := freeEquiv_lPoly_iff.mp hPQ
    rcases hQeq with rfl | rfl | rfl | rfl
    · rw [lPolyAt_subset_squareBoardFinset_iff] at hQB
      by_cases hy : y = 1
      · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.not_disjoint_iff.mpr ⟨(x, 1), ?_, ?_⟩⟩
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
        · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · by_cases hx : x = 1
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, 2), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot1At_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x = (b : ℤ) + 2
      · refine ⟨P₂, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, y), ?_, ?_⟩⟩
        · exact mem_lRot1At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
        · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · by_cases hy : y = 1
        · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 1, 1), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, y), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot2At_subset_squareBoardFinset_iff] at hQB
      by_cases hy : y = (b : ℤ) + 2
      · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
          Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
        · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
        · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · by_cases hx : x = (b : ℤ) + 2
        · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, (b : ℤ) + 1), ?_, ?_⟩⟩
          · exact mem_lRot2At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(x, 1), ?_, ?_⟩⟩
          · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot3At_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x = 1
      · refine ⟨P₀, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨(1, y), ?_, ?_⟩⟩
        · exact mem_lRot3At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · by_cases hy : y = (b : ℤ) + 2
        · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            Finset.not_disjoint_iff.mpr ⟨(2, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, y), ?_, ?_⟩⟩
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- For every $b \ge 1$, the clumsy free packing number of $L_{1,b}$ satisfies
$cp^{free}(L_{1,b}) \le 4$. -/
theorem cpFree_lPoly_one_le_four {b : ℕ} (hb : 1 ≤ b) : cpFree (lPoly 1 b) ≤ 4 := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [cpFree_lPoly_diag (le_refl 1)]
    omega
  · have hpack := cpFree_le_of_isFreePacking (isFreePacking_lPoly_one hb2)
    have hcard : ({lPolyAt 1 b 1 2, lRot1At 1 b ((b : ℤ) + 1) 1,
        lRot2At 1 b ((b : ℤ) + 2) ((b : ℤ) + 1), lRot3At 1 b 2 ((b : ℤ) + 2)} :
          Finset (Finset (ℤ × ℤ))).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    exact hpack.trans hcard

/-- For every $b \ge 1$, $2 \le cp^{free}(L_{1,b}) \le 4$. -/
theorem cpFree_lPoly_one_bounds {b : ℕ} (hb : 1 ≤ b) :
    2 ≤ cpFree (lPoly 1 b) ∧ cpFree (lPoly 1 b) ≤ 4 :=
  ⟨two_le_cpFree_lPoly (le_refl 1) hb, cpFree_lPoly_one_le_four hb⟩

/-- Explicit $5$-piece free packing of $L_{a,b}$ on the $(a + b + 1) \times (a + b + 1)$ board
for $2 \le a < b$. -/
theorem isFreePacking_lPoly_five {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    IsFreePacking (squareBoardFinset (lPoly a b).card) (lPoly a b)
      {lPolyAt a b 1 2, lRot1At a b ((b : ℤ) + 1) 1,
        lRot2At a b ((b : ℤ) + 2) ((b : ℤ) + 1), lRot3At a b 2 ((b : ℤ) + 2),
        lRot2At a b ((a : ℤ) + b + 1) ((b : ℤ) + 3)} := by
  let P₀ := lPolyAt a b 1 2
  let P₁ := lRot1At a b ((b : ℤ) + 1) 1
  let P₂ := lRot2At a b ((b : ℤ) + 2) ((b : ℤ) + 1)
  let P₃ := lRot3At a b 2 ((b : ℤ) + 2)
  let P₄ := lRot2At a b ((a : ℤ) + b + 1) ((b : ℤ) + 3)
  rw [isFreePacking_iff_of_nonempty (lPoly_nonempty a b)]
  have h0_fit : P₀ ⊆ squareBoardFinset (lPoly a b).card := by
    rw [lPolyAt_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h1_fit : P₁ ⊆ squareBoardFinset (lPoly a b).card := by
    rw [lRot1At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h2_fit : P₂ ⊆ squareBoardFinset (lPoly a b).card := by
    rw [lRot2At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h3_fit : P₃ ⊆ squareBoardFinset (lPoly a b).card := by
    rw [lRot3At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h4_fit : P₄ ⊆ squareBoardFinset (lPoly a b).card := by
    rw [lRot2At_subset_squareBoardFinset_iff, card_lPoly]; omega
  have h01 : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₁
    simp only [P₀, P₁, mem_lPolyAt, mem_lRot1At] at hv₀ hv₁; omega
  have h02 : Disjoint P₀ P₂ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₂
    simp only [P₀, P₂, mem_lPolyAt, mem_lRot2At] at hv₀ hv₂; omega
  have h03 : Disjoint P₀ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₃
    simp only [P₀, P₃, mem_lPolyAt, mem_lRot3At] at hv₀ hv₃; omega
  have h04 : Disjoint P₀ P₄ := by
    rw [Finset.disjoint_left]; intro v hv₀ hv₄
    simp only [P₀, P₄, mem_lPolyAt, mem_lRot2At] at hv₀ hv₄; omega
  have h12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [P₁, P₂, mem_lRot1At, mem_lRot2At] at hv₁ hv₂; omega
  have h13 : Disjoint P₁ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₃
    simp only [P₁, P₃, mem_lRot1At, mem_lRot3At] at hv₁ hv₃; omega
  have h14 : Disjoint P₁ P₄ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₄
    simp only [P₁, P₄, mem_lRot1At, mem_lRot2At] at hv₁ hv₄; omega
  have h23 : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₃
    simp only [P₂, P₃, mem_lRot2At, mem_lRot3At] at hv₂ hv₃; omega
  have h24 : Disjoint P₂ P₄ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₄
    simp only [P₂, P₄, mem_lRot2At] at hv₂ hv₄; omega
  have h34 : Disjoint P₃ P₄ := by
    rw [Finset.disjoint_left]; intro v hv₃ hv₄
    simp only [P₃, P₄, mem_lRot3At, mem_lRot2At] at hv₃ hv₄; omega
  have hval : IsValidArrangement (squareBoardFinset (lPoly a b).card) {P₀, P₁, P₂, P₃, P₄} := by
    refine isValidArrangement_insert (isValidArrangement_insert (isValidArrangement_insert
      (isValidArrangement_insert ((isValidArrangement_singleton _ _).mpr h4_fit)
        h3_fit ?_) h2_fit ?_) h1_fit ?_) h0_fit ?_
    · intro R hR; rw [Finset.mem_singleton.mp hR]; exact h34
    · intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact h23
      · rw [Finset.mem_singleton.mp hR']; exact h24
    · intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact h12
      · exact h13
      · exact h14
    · intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl | rfl
      · exact h01
      · exact h02
      · exact h03
      · exact h04
  refine ⟨?_, hval, ?_⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact freeEquiv_lPolyAt a b _ _
    · exact freeEquiv_lRot1At a b _ _
    · exact freeEquiv_lRot2At a b _ _
    · exact freeEquiv_lRot3At a b _ _
    · exact freeEquiv_lRot2At a b _ _
  · intro Q hPQ hQB
    rw [card_lPoly] at hQB
    obtain ⟨x, y, hQeq⟩ := freeEquiv_lPoly_iff.mp hPQ
    rcases hQeq with rfl | rfl | rfl | rfl
    · rw [lPolyAt_subset_squareBoardFinset_iff] at hQB
      by_cases hy : y = 1
      · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.not_disjoint_iff.mpr ⟨(x, 1), ?_, ?_⟩⟩
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · by_cases hx : x = 1
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
            Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot1At_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x = (b : ℤ) + 1
      · by_cases hy : y = 1
        · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 1, 1), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, y), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _)),
          Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, y), ?_, ?_⟩⟩
        · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot2At_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x ≤ (b : ℤ) + 2
      · by_cases hy : y = (b : ℤ) + 1
        · by_cases hx1 : x ≤ (b : ℤ) + 1
          · refine ⟨P₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.not_disjoint_iff.mpr ⟨(x, 1), ?_, ?_⟩⟩
            · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
            · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _)),
              Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, 1), ?_, ?_⟩⟩
            · exact mem_lRot2At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
            · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
            Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · by_cases hy : y ≤ (b : ℤ) + 2
        · by_cases hy1 : y = (b : ℤ) + 1
          · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _)),
              Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, (b : ℤ) + 1), ?_, ?_⟩⟩
            · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
            · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
              Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, (b : ℤ) + 2), ?_, ?_⟩⟩
            · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
            · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨P₄, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
            Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 3), ?_, ?_⟩⟩
          · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lRot2At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot3At_subset_squareBoardFinset_iff] at hQB
      by_cases hx : x = 1
      · by_cases hy : y ≤ (b : ℤ) + 2
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, y), ?_, ?_⟩⟩
          · exact mem_lRot3At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · refine ⟨P₀, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(1, (b : ℤ) + 2), ?_, ?_⟩⟩
          · exact mem_lRot3At.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · by_cases hy : y ≤ (b : ℤ) + 1
        · refine ⟨P₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ) + 2, y), ?_, ?_⟩⟩
          · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · by_cases hy2 : y = (b : ℤ) + 2
          · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
              Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
            · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
            · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · refine ⟨P₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
              Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ) + 2), ?_, ?_⟩⟩
            · exact mem_lRot3At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
            · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)

/-- For every $L$-polyomino $L_{a,b}$ with $1 \le a \le b$, $cp^{free}(L_{a,b}) \le 5$. -/
theorem cpFree_lPoly_le_five {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    cpFree (lPoly a b) ≤ 5 := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · exact (cpFree_lPoly_one_le_four hb).trans (by decide)
  · rcases eq_or_lt_of_le hb with rfl | hab
    · rw [cpFree_lPoly_diag ha]
      decide
    · have hpack := cpFree_le_of_isFreePacking (isFreePacking_lPoly_five ha2 hab)
      have hcard : ({lPolyAt a b 1 2, lRot1At a b ((b : ℤ) + 1) 1,
          lRot2At a b ((b : ℤ) + 2) ((b : ℤ) + 1), lRot3At a b 2 ((b : ℤ) + 2),
          lRot2At a b ((a : ℤ) + b + 1) ((b : ℤ) + 3)} :
            Finset (Finset (ℤ × ℤ))).card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))
      exact hpack.trans hcard

/-- For every $L$-polyomino $L_{a,b}$ with $1 \le a \le b$, $2 \le cp^{free}(L_{a,b}) \le 5$. -/
theorem cpFree_lPoly_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    2 ≤ cpFree (lPoly a b) ∧ cpFree (lPoly a b) ≤ 5 :=
  ⟨two_le_cpFree_lPoly ha hb, cpFree_lPoly_le_five ha hb⟩

end LFreeBounds

/-! ### Explicit examples: `L_{3,6}` and `L_{2,7}` on the 10 x 10 board -/

section LExamples

/-- Explicit $3$-piece free packing of $L_{3,6}$ on the $10 \times 10$ board, using unrotated
anchors $(2, 1)$, $(3, 4)$, and $(7, 4)$. -/
theorem l36FreePacking :
    IsFreePacking (squareBoardFinset 10) (lPoly 3 6)
      {lPolyAt 3 6 2 1, lPolyAt 3 6 3 4, lPolyAt 3 6 7 4} := by
  let Q₁ := lPolyAt 3 6 2 1
  let Q₂ := lPolyAt 3 6 3 4
  let Q₃ := lPolyAt 3 6 7 4
  rw [isFreePacking_iff_of_nonempty (lPoly_nonempty 3 6)]
  have h1_fit : Q₁ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h2_fit : Q₂ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h3_fit : Q₃ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h12 : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [Q₁, Q₂, mem_lPolyAt] at hv₁ hv₂; omega
  have h13 : Disjoint Q₁ Q₃ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₃
    simp only [Q₁, Q₃, mem_lPolyAt] at hv₁ hv₃; omega
  have h23 : Disjoint Q₂ Q₃ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₃
    simp only [Q₂, Q₃, mem_lPolyAt] at hv₂ hv₃; omega
  have hval : IsValidArrangement (squareBoardFinset 10) {Q₁, Q₂, Q₃} := by
    refine isValidArrangement_insert (isValidArrangement_insert
      ((isValidArrangement_singleton _ _).mpr h3_fit) h2_fit ?_) h1_fit ?_
    · intro R hR; rw [Finset.mem_singleton.mp hR]; exact h23
    · intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact h12
      · rw [Finset.mem_singleton.mp hR']; exact h13
  refine ⟨?_, hval, ?_⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl <;> exact freeEquiv_lPolyAt 3 6 _ _
  · intro Q hPQ hQB
    obtain ⟨x, y, hQeq⟩ := freeEquiv_lPoly_iff.mp hPQ
    rcases hQeq with rfl | rfl | rfl | rfl
    · rw [lPolyAt_subset_squareBoardFinset_iff] at hQB
      by_cases hx2 : x ≤ 2
      · refine ⟨Q₁, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨(2, y), ?_, ?_⟩⟩
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · by_cases hx6 : x ≤ 6
        · refine ⟨Q₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)),
            Finset.not_disjoint_iff.mpr ⟨(7, 4), ?_, ?_⟩⟩
          · exact mem_lPolyAt.mpr (Or.inr ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)
    · rw [lRot1At_subset_squareBoardFinset_iff] at hQB
      by_cases hx8 : x ≤ 8
      · refine ⟨Q₁, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨(2, y), ?_, ?_⟩⟩
        · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · by_cases hy1 : y = 1
        · refine ⟨Q₁, Finset.mem_insert_self _ _,
            Finset.not_disjoint_iff.mpr ⟨(5, 1), ?_, ?_⟩⟩
          · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
          · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · by_cases hy4 : y ≤ 4
          · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)),
              Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_, ?_⟩⟩
            · exact mem_lRot1At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
            · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
          · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)),
              Finset.not_disjoint_iff.mpr ⟨(7, y), ?_, ?_⟩⟩
            · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
            · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot2At_subset_squareBoardFinset_iff] at hQB
      by_cases hx6 : x ≤ 6
      · refine ⟨Q₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_, ?_⟩⟩
        · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
          Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_, ?_⟩⟩
        · exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
        · exact mem_lPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
    · rw [lRot3At_subset_squareBoardFinset_iff] at hQB
      by_cases hx3 : x ≤ 3
      · refine ⟨Q₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.not_disjoint_iff.mpr ⟨(3, y), ?_, ?_⟩⟩
        · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
          Finset.not_disjoint_iff.mpr ⟨(7, y), ?_, ?_⟩⟩
        · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- Upper bound $cp^{free}(L_{3,6}) \le 3$ from `l36FreePacking`. -/
theorem cpFree_lPoly_three_six_le : cpFree (lPoly 3 6) ≤ 3 := by
  have hpack : IsFreePacking (squareBoardFinset (lPoly 3 6).card) (lPoly 3 6)
      {lPolyAt 3 6 2 1, lPolyAt 3 6 3 4, lPolyAt 3 6 7 4} := by
    simpa [card_lPoly] using l36FreePacking
  have hle := cpFree_le_of_isFreePacking hpack
  have hcard : ({lPolyAt 3 6 2 1, lPolyAt 3 6 3 4, lPolyAt 3 6 7 4} :
      Finset (Finset (ℤ × ℤ))).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (by simp)))
  exact hle.trans hcard

/-- Bounds $2 \le cp^{free}(L_{3,6}) \le 3$. -/
theorem cpFree_lPoly_three_six_bounds :
    2 ≤ cpFree (lPoly 3 6) ∧ cpFree (lPoly 3 6) ≤ 3 :=
  ⟨two_le_cpFree_lPoly (by decide) (by decide), cpFree_lPoly_three_six_le⟩

/-- Explicit $4$-piece free packing of $L_{2,7}$ on the $10 \times 10$ board, using unrotated
anchors $(1, 1)$, $(2, 3)$, $(5, 3)$, and $(8, 3)$. -/
theorem l27FreePacking :
    IsFreePacking (squareBoardFinset 10) (lPoly 2 7)
      {lPolyAt 2 7 1 1, lPolyAt 2 7 2 3, lPolyAt 2 7 5 3, lPolyAt 2 7 8 3} := by
  let Q₁ := lPolyAt 2 7 1 1
  let Q₂ := lPolyAt 2 7 2 3
  let Q₃ := lPolyAt 2 7 5 3
  let Q₄ := lPolyAt 2 7 8 3
  rw [isFreePacking_iff_of_nonempty (lPoly_nonempty 2 7)]
  have h1_fit : Q₁ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h2_fit : Q₂ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h3_fit : Q₃ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h4_fit : Q₄ ⊆ squareBoardFinset 10 := by
    rw [lPolyAt_subset_squareBoardFinset_iff]; omega
  have h12 : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [Q₁, Q₂, mem_lPolyAt] at hv₁ hv₂; omega
  have h13 : Disjoint Q₁ Q₃ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₃
    simp only [Q₁, Q₃, mem_lPolyAt] at hv₁ hv₃; omega
  have h14 : Disjoint Q₁ Q₄ := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₄
    simp only [Q₁, Q₄, mem_lPolyAt] at hv₁ hv₄; omega
  have h23 : Disjoint Q₂ Q₃ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₃
    simp only [Q₂, Q₃, mem_lPolyAt] at hv₂ hv₃; omega
  have h24 : Disjoint Q₂ Q₄ := by
    rw [Finset.disjoint_left]; intro v hv₂ hv₄
    simp only [Q₂, Q₄, mem_lPolyAt] at hv₂ hv₄; omega
  have h34 : Disjoint Q₃ Q₄ := by
    rw [Finset.disjoint_left]; intro v hv₃ hv₄
    simp only [Q₃, Q₄, mem_lPolyAt] at hv₃ hv₄; omega
  have hval : IsValidArrangement (squareBoardFinset 10) {Q₁, Q₂, Q₃, Q₄} := by
    refine isValidArrangement_insert (isValidArrangement_insert (isValidArrangement_insert
      ((isValidArrangement_singleton _ _).mpr h4_fit) h3_fit ?_) h2_fit ?_) h1_fit ?_
    · intro R hR; rw [Finset.mem_singleton.mp hR]; exact h34
    · intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact h23
      · rw [Finset.mem_singleton.mp hR']; exact h24
    · intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact h12
      · exact h13
      · exact h14
  have hrow3 : ∀ x : ℤ, 1 ≤ x → x ≤ 10 →
      ∃ R ∈ ({Q₁, Q₂, Q₃, Q₄} : Finset (Finset (ℤ × ℤ))), (x, 3) ∈ R := by
    intro x hx1 hx10
    by_cases hx1' : x = 1
    · exact ⟨Q₁, Finset.mem_insert_self _ _, by subst hx1'; simp [Q₁]⟩
    · by_cases hx4 : x ≤ 4
      · exact ⟨Q₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simp [Q₂]; omega⟩
      · by_cases hx7 : x ≤ 7
        · exact ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)), by simp [Q₃]; omega⟩
        · exact ⟨Q₄, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), by simp [Q₄]; omega⟩
  refine ⟨?_, hval, ?_⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl <;> exact freeEquiv_lPolyAt 2 7 _ _
  · intro Q hPQ hQB
    obtain ⟨x, y, hQeq⟩ := freeEquiv_lPoly_iff.mp hPQ
    rcases hQeq with rfl | rfl | rfl | rfl
    · rw [lPolyAt_subset_squareBoardFinset_iff] at hQB
      obtain ⟨R, hRmem, hR3⟩ := hrow3 x (by omega) (by omega)
      refine ⟨R, hRmem, Finset.not_disjoint_iff.mpr ⟨(x, 3), ?_, hR3⟩⟩
      exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot1At_subset_squareBoardFinset_iff] at hQB
      by_cases hy3 : y ≤ 3
      · obtain ⟨R, hRmem, hR3⟩ := hrow3 x (by omega) (by omega)
        refine ⟨R, hRmem, Finset.not_disjoint_iff.mpr ⟨(x, 3), ?_, hR3⟩⟩
        exact mem_lRot1At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      · refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _)),
          Finset.not_disjoint_iff.mpr ⟨(5, y), ?_, ?_⟩⟩
        · exact mem_lRot1At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
        · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot2At_subset_squareBoardFinset_iff] at hQB
      obtain ⟨R, hRmem, hR3⟩ := hrow3 x (by omega) (by omega)
      refine ⟨R, hRmem, Finset.not_disjoint_iff.mpr ⟨(x, 3), ?_, hR3⟩⟩
      exact mem_lRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [lRot3At_subset_squareBoardFinset_iff] at hQB
      refine ⟨Q₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)),
        Finset.not_disjoint_iff.mpr ⟨(5, y), ?_, ?_⟩⟩
      · exact mem_lRot3At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)
      · exact mem_lPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- Upper bound $cp^{free}(L_{2,7}) \le 4$ from `l27FreePacking`. -/
theorem cpFree_lPoly_two_seven_le : cpFree (lPoly 2 7) ≤ 4 := by
  have hpack : IsFreePacking (squareBoardFinset (lPoly 2 7).card) (lPoly 2 7)
      {lPolyAt 2 7 1 1, lPolyAt 2 7 2 3, lPolyAt 2 7 5 3, lPolyAt 2 7 8 3} := by
    simpa [card_lPoly] using l27FreePacking
  have hle := cpFree_le_of_isFreePacking hpack
  have hcard : ({lPolyAt 2 7 1 1, lPolyAt 2 7 2 3, lPolyAt 2 7 5 3, lPolyAt 2 7 8 3} :
      Finset (Finset (ℤ × ℤ))).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  exact hle.trans hcard

end LExamples

/-! ### Open conjecture in Section 4.2 (`conj:fixed L polyominoes`) -/

section LConjecture

/-- Statement of the Section 4.2 fixed $L$-polyomino upper-bound conjecture for positive integers
$b < a$:
$cp^{fix}(L_{a,b}) \le \lfloor \frac{n}{(a+2)^2 + a} \rfloor (a + 1) +
\lceil \frac{n - \lceil \frac{n}{(a+1)^2 + a} \rceil (a+1)^2 - a}{a + 1} \rceil$,
where $n = |L_{a,b}| = a + b + 1$. -/
def fixedLConjectureProp : Prop :=
  ∀ a b : ℕ, 1 ≤ b → b < a →
    let n : ℝ := ((lPoly a b).card : ℝ)
    ((cpFixed (lPoly a b) : ℕ) : ℤ) ≤
      ⌊n / (((a : ℝ) + 2) ^ 2 + (a : ℝ))⌋ * ((a : ℤ) + 1) +
        ⌈(n - (⌈n / (((a : ℝ) + 1) ^ 2 + (a : ℝ))⌉ : ℝ) * (((a : ℝ) + 1) ^ 2) - (a : ℝ)) /
          ((a : ℝ) + 1)⌉

/-- Definitional unfolding of `fixedLConjectureProp`. -/
lemma fixedLConjectureProp_def :
    fixedLConjectureProp ↔
      ∀ a b : ℕ, 1 ≤ b → b < a →
        let n : ℝ := ((lPoly a b).card : ℝ)
        ((cpFixed (lPoly a b) : ℕ) : ℤ) ≤
          ⌊n / (((a : ℝ) + 2) ^ 2 + (a : ℝ))⌋ * ((a : ℤ) + 1) +
            ⌈(n - (⌈n / (((a : ℝ) + 1) ^ 2 + (a : ℝ))⌉ : ℝ) * (((a : ℝ) + 1) ^ 2) - (a : ℝ)) /
              ((a : ℝ) + 1)⌉ :=
  Iff.rfl

/-- The Section 4.2 fixed-$L$ upper-bound conjecture `fixedLConjectureProp` is false, already at
$a = 2, b = 1$ (where $n = 4$, the conjectured right-hand side evaluates to $-2$, and
$cp^{fix}(L_{2,1}) \ge 1$). -/
theorem not_fixedLConjectureProp : ¬ fixedLConjectureProp := by
  intro hconj
  have h21 := hconj 2 1 le_rfl (by decide)
  dsimp only at h21
  simp only [Nat.cast_ofNat] at h21
  have hcard : ((lPoly 2 1).card : ℝ) = 4 := by
    rw [card_lPoly]
    norm_num
  have hfl : ⌊((lPoly 2 1).card : ℝ) / (((2 : ℝ) + 2) ^ 2 + 2)⌋ = 0 := by
    rw [hcard, Int.floor_eq_iff]
    constructor <;> norm_num
  have hceil1 : ⌈((lPoly 2 1).card : ℝ) / (((2 : ℝ) + 1) ^ 2 + 2)⌉ = 1 := by
    rw [hcard, Int.ceil_eq_iff]
    constructor <;> norm_num
  rw [hfl, hceil1, hcard] at h21
  have hceil2 :
      ⌈((4 : ℝ) - ((1 : ℤ) : ℝ) * ((2 : ℝ) + 1) ^ 2 - 2) / ((2 : ℝ) + 1)⌉ = -2 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  rw [hceil2] at h21
  have hcp : (1 : ℤ) ≤ ((cpFixed (lPoly 2 1) : ℕ) : ℤ) := by
    exact_mod_cast one_le_cpFixed_lPoly 2 1
  omega

end LConjecture

end Papers.arxiv_2203_06675
