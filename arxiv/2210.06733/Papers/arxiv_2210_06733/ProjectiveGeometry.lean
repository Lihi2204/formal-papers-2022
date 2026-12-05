module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Mallik, Bahattin Yildiz, "Codes
   from incidence matrices of hypergraphs", arXiv:2210.06733 (v1),
   https://arxiv.org/abs/2210.06733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2210_06733.Defs

/-!
# Projective Geometry Hypergraph Codes (`PG(n - 1, 2)`)

This module formalizes the foundational definitions, cocycle lower bound, and hyperoval
characterization for Subsection 2.2 ("A special case: projective plane", lines 251–308) of
Sudipta Mallik and Bahattin Yildiz, *Codes from incidence matrices of hypergraphs*
(`arXiv:2210.06733v1`), under standard Lean axioms. The equality characterizations for
Theorem 2.9(2)–(3), Corollary 2.10, and Example 2.11 (the Fano plane) are completed in
`Papers.«arxiv-2210.06733».ProjectiveGeometryBounds`.

## Main Definitions

- `PGPoint n`: points of `PG(n - 1, 2)`, represented as nonzero vectors in `Fin n → ZMod 2` and
  equipped with the canonical bijection `pgPointEquivProjectivization` to
  `Projectivization (ZMod 2) (Fin n → ZMod 2)`.
- `PGLine n`: lines of `PG(n - 1, 2)` (3-point subsets `{p, q, p + q}` corresponding to
  2-dimensional subspaces of `Fin n → ZMod 2`).
- `pgHypergraph n`: the 3-uniform projective geometry hypergraph on vertex set `PGPoint n` and
  edge set `PGLine n`.
- `IsPGHyperoval`: geometric definition of a hyperoval in `PG(n - 1, 2)` (a nonempty point set
  meeting every line in `0` or `2` points) and `affineHyperoval w`, the affine hyperplane
  complement `{p : PGPoint n | w ⬝ᵥ p = 1}`.

## Main Results

- `pg_eonv_eq_empty_iff`: Theorem 2.9(1), characterizing `|eonv(A)| = 0` as `A = ∅` or `A` is a
  hyperoval.
- `pg_card_eonv_ge_of_pos`: Theorem 2.9(2) lower bound, proving `|eonv(A)| ≥ 2^(n - 1) - 1`
  whenever `|eonv(A)| > 0`.
- `card_eonv_inter_pgLinesIn_ge`: additive-subgroup cocycle lower bound used in
  `ProjectiveGeometryBounds` to establish the Theorem 2.9(2)–(3) equality characterizations.
-/

namespace Papers.arxiv_2210_06733

public section

open Finset Matrix Submodule TauCeti

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  revert x
  decide

private lemma zmod2_units_eq_one (u : (ZMod 2)ˣ) : u = 1 := by
  revert u
  decide

private lemma vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod2_add_self (v i)

private lemma vec_add_eq_zero_iff {n : ℕ} {u v : Fin n → ZMod 2} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    calc
      u = u + (v + v) := by rw [vec_add_self, add_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = v := by rw [h, zero_add]
  · rintro rfl
    exact vec_add_self u

private lemma vec_add_cancel_left {n : ℕ} (u v : Fin n → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, vec_add_self, zero_add]

private lemma vec_add_cancel_right {n : ℕ} (u v : Fin n → ZMod 2) : (u + v) + v = u := by
  rw [add_assoc, vec_add_self, add_zero]

private lemma exists_apply_eq_one_of_ne_zero {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    ∃ i : Fin n, v i = 1 := by
  by_contra! h
  apply hv
  ext i
  rcases zmod2_eq_zero_or_one (v i) with h0 | h1
  · exact h0
  · exact (h i h1).elim

/-! ### Points and lines of `PG(n - 1, 2)` -/

/-- A point of the binary projective space `PG(n - 1, 2)` is a 1-dimensional subspace of
`𝔽₂ⁿ = Fin n → ZMod 2`, canonically represented by its unique nonzero vector
(Subsection 2.2, p. 5, line 251). -/
abbrev PGPoint (n : ℕ) : Type :=
  {v : Fin n → ZMod 2 // v ≠ 0}

private lemma isEmpty_pgPoint_zero : IsEmpty (PGPoint 0) :=
  ⟨fun p ↦ p.2 (Subsingleton.elim p.1 0)⟩

/-- Canonical bijection between `PGPoint n` and `Projectivization (ZMod 2) (Fin n → ZMod 2)`
(1-dimensional subspaces of `𝔽₂ⁿ`). -/
noncomputable def pgPointEquivProjectivization (n : ℕ) :
    PGPoint n ≃ Projectivization (ZMod 2) (Fin n → ZMod 2) where
  toFun p := Projectivization.mk' (ZMod 2) p
  invFun p := ⟨p.rep, p.rep_ne_zero⟩
  left_inv p := by
    have hmk :
        Projectivization.mk' (ZMod 2) ⟨(Projectivization.mk' (ZMod 2) p).rep,
          (Projectivization.mk' (ZMod 2) p).rep_ne_zero⟩ =
        Projectivization.mk' (ZMod 2) p := by
      rw [Projectivization.mk'_eq_mk, Projectivization.mk_rep]
    rcases (Projectivization.mk'_eq_mk'_iff (ZMod 2) _ _).mp hmk with ⟨a, ha⟩
    rw [zmod2_units_eq_one a, one_smul] at ha
    exact ha.symm
  right_inv p := Projectivization.mk_rep p

lemma card_pgPoint (n : ℕ) : Fintype.card (PGPoint n) = 2 ^ n - 1 := by
  have h0 : Fintype.card {x : Fin n → ZMod 2 // x = 0} = 1 :=
    Fintype.card_ofSubsingleton ⟨0, rfl⟩
  rw [Fintype.card_subtype_compl, h0]
  simp

/-- Given two distinct points `p ≠ q` of `PG(n - 1, 2)`, the third nonzero point `p + q` on the
2-dimensional subspace spanned by `p` and `q`. -/
def pgThirdPoint {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) : PGPoint n :=
  ⟨p.1 + q.1, by
    intro h
    exact hpq (Subtype.ext (vec_add_eq_zero_iff.mp h))⟩

@[simp]
lemma pgThirdPoint_val {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    (pgThirdPoint p q hpq).1 = p.1 + q.1 := by rfl

lemma pgThirdPoint_ne_left {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    pgThirdPoint p q hpq ≠ p := by
  intro h
  have hval : p.1 + q.1 = p.1 := congrArg Subtype.val h
  have hq : q.1 = 0 := by
    calc
      q.1 = p.1 + (p.1 + q.1) := (vec_add_cancel_left p.1 q.1).symm
      _ = p.1 + p.1 := by rw [hval]
      _ = 0 := vec_add_self p.1
  exact q.2 hq

lemma pgThirdPoint_ne_right {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    pgThirdPoint p q hpq ≠ q := by
  intro h
  have hval : p.1 + q.1 = q.1 := congrArg Subtype.val h
  have hp : p.1 = 0 := by
    calc
      p.1 = (p.1 + q.1) + q.1 := (vec_add_cancel_right p.1 q.1).symm
      _ = q.1 + q.1 := by rw [hval]
      _ = 0 := vec_add_self q.1
  exact p.2 hp

/-- A subset `L` of `PGPoint n` is a projective line of `PG(n - 1, 2)` if it is the 3-element set
`{p, q, p + q}` of nonzero vectors of a 2-dimensional subspace of `𝔽₂ⁿ` (Subsection 2.2, p. 5,
line 251). -/
def IsPGLine {n : ℕ} (L : Finset (PGPoint n)) : Prop :=
  ∃ p : PGPoint n, ∃ q : PGPoint n, ∃ hpq : p ≠ q, L = {p, q, pgThirdPoint p q hpq}

lemma isPGLine_def {n : ℕ} (L : Finset (PGPoint n)) :
    IsPGLine L =
      ∃ p : PGPoint n, ∃ q : PGPoint n, ∃ hpq : p ≠ q, L = {p, q, pgThirdPoint p q hpq} := by
  rfl

@[simp]
lemma isPGLine_iff {n : ℕ} (L : Finset (PGPoint n)) :
    IsPGLine L ↔
      ∃ p : PGPoint n, ∃ q : PGPoint n, ∃ hpq : p ≠ q, L = {p, q, pgThirdPoint p q hpq} := by
  rfl

instance instDecidablePredIsPGLine (n : ℕ) : DecidablePred (IsPGLine (n := n)) :=
  fun L ↦
    decidable_of_iff
      (∃ p : PGPoint n, ∃ q : PGPoint n, ∃ hpq : p ≠ q, L = {p, q, pgThirdPoint p q hpq})
      (isPGLine_iff L).symm

/-- The type of projective lines in `PG(n - 1, 2)`. -/
abbrev PGLine (n : ℕ) : Type :=
  {L : Finset (PGPoint n) // IsPGLine L}

/-- The unique projective line passing through two distinct points `p ≠ q` in `PG(n - 1, 2)`. -/
def pgLineOfPair {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) : PGLine n :=
  ⟨{p, q, pgThirdPoint p q hpq}, ⟨p, q, hpq, rfl⟩⟩

@[simp]
lemma pgLineOfPair_val {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    (pgLineOfPair p q hpq).1 = {p, q, pgThirdPoint p q hpq} := by rfl

lemma mem_pgLineOfPair_left {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    p ∈ (pgLineOfPair p q hpq).1 := by
  simp [pgLineOfPair]

lemma mem_pgLineOfPair_right {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    q ∈ (pgLineOfPair p q hpq).1 := by
  simp [pgLineOfPair]

lemma mem_pgLineOfPair_third {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q) :
    pgThirdPoint p q hpq ∈ (pgLineOfPair p q hpq).1 := by
  simp [pgLineOfPair]

lemma card_pgLine_val {n : ℕ} (L : PGLine n) : #(L.1) = 3 := by
  rcases L.2 with ⟨p, q, hpq, hL⟩
  rw [hL, Finset.card_insert_of_notMem, Finset.card_pair (pgThirdPoint_ne_right p q hpq).symm]
  simp [hpq, (pgThirdPoint_ne_left p q hpq).symm]

/-- Any projective line `L` containing two distinct points `u ≠ v` is equal to
`pgLineOfPair u v huv`. -/
theorem pgLine_eq_pgLineOfPair {n : ℕ} (L : PGLine n) {u v : PGPoint n}
    (hu : u ∈ L.1) (hv : v ∈ L.1) (huv : u ≠ v) :
    L = pgLineOfPair u v huv := by
  apply Subtype.ext
  rcases L.2 with ⟨p, q, hpq, hL⟩
  rw [hL] at hu hv ⊢
  rw [pgLineOfPair_val]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have h1 : pgThirdPoint p q hpq ≠ p := pgThirdPoint_ne_left p q hpq
  have h2 : pgThirdPoint p q hpq ≠ q := pgThirdPoint_ne_right p q hpq
  have hqp : pgThirdPoint q p hpq.symm = pgThirdPoint p q hpq := by
    apply Subtype.ext
    simp [add_comm]
  have hp3 : pgThirdPoint p (pgThirdPoint p q hpq) h1.symm = q := by
    apply Subtype.ext
    simp [vec_add_cancel_left]
  have h3p : pgThirdPoint (pgThirdPoint p q hpq) p h1 = q := by
    apply Subtype.ext
    simp [add_comm, vec_add_cancel_left]
  have hq3 : pgThirdPoint q (pgThirdPoint p q hpq) h2.symm = p := by
    apply Subtype.ext
    simp [add_comm p.1 q.1, vec_add_cancel_left]
  have h3q : pgThirdPoint (pgThirdPoint p q hpq) q h2 = p := by
    apply Subtype.ext
    simp [vec_add_cancel_right]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · rw [hp3]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [hqp]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (huv rfl).elim
  · rw [hq3]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [h3p]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [h3q]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (huv rfl).elim

/-- The projective geometry hypergraph `PG(n - 1, 2)` whose vertices are points `PGPoint n` and
whose edges are projective lines `PGLine n` (Subsection 2.2, p. 5, line 251). -/
def pgHypergraph (n : ℕ) : IndexedHypergraph (PGPoint n) (PGLine n) where
  edge L := L.1

@[simp]
lemma pgHypergraph_edge (n : ℕ) (L : PGLine n) :
    (pgHypergraph n).edge L = L.1 := by rfl

theorem isSimple_pgHypergraph (n : ℕ) : (pgHypergraph n).IsSimple := by
  rw [IndexedHypergraph.isSimple_iff]
  exact Subtype.val_injective

theorem isUniform_pgHypergraph (n : ℕ) : (pgHypergraph n).IsUniform 3 := by
  rw [IndexedHypergraph.isUniform_iff]
  exact fun L ↦ card_pgLine_val L

/-! ### Indicator, linearity defect, and cocycle identity on `𝔽₂ⁿ` -/

/-- The indicator function of a point set `A ⊆ PG(n - 1, 2)` extended to `Fin n → ZMod 2` by
setting its value at `0` to `0`. -/
def pgInd {n : ℕ} (A : Finset (PGPoint n)) (v : Fin n → ZMod 2) : ZMod 2 :=
  if hv : v ≠ 0 then (if ⟨v, hv⟩ ∈ A then 1 else 0) else 0

@[simp]
lemma pgInd_zero {n : ℕ} (A : Finset (PGPoint n)) : pgInd A 0 = 0 := by
  simp [pgInd]

@[simp]
lemma pgInd_coe {n : ℕ} (A : Finset (PGPoint n)) (p : PGPoint n) :
    pgInd A p.1 = if p ∈ A then 1 else 0 := by
  simp [pgInd, p.2]

@[simp]
lemma pgInd_empty {n : ℕ} (v : Fin n → ZMod 2) :
    pgInd (∅ : Finset (PGPoint n)) v = 0 := by
  simp [pgInd]

lemma pgInd_symmDiff {n : ℕ} (A B : Finset (PGPoint n)) (v : Fin n → ZMod 2) :
    pgInd (symmDiff A B) v = pgInd A v + pgInd B v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · let p : PGPoint n := ⟨v, hv⟩
    change pgInd (symmDiff A B) p.1 = pgInd A p.1 + pgInd B p.1
    rw [pgInd_coe, pgInd_coe, pgInd_coe]
    simp only [Finset.mem_symmDiff]
    by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [hA, hB]
    rfl

/-- The linearity defect `δ_A(x, y) = 1_A(x + y) + 1_A(x) + 1_A(y) ∈ ZMod 2` measuring whether
the triple `{x, y, x + y}` meets `A` in an odd number of points. -/
def pgDefect {n : ℕ} (A : Finset (PGPoint n)) (x y : Fin n → ZMod 2) : ZMod 2 :=
  pgInd A (x + y) + pgInd A x + pgInd A y

lemma pgDefect_apply {n : ℕ} (A : Finset (PGPoint n)) (x y : Fin n → ZMod 2) :
    pgDefect A x y = pgInd A (x + y) + pgInd A x + pgInd A y := by rfl

lemma pgDefect_comm {n : ℕ} (A : Finset (PGPoint n)) (x y : Fin n → ZMod 2) :
    pgDefect A x y = pgDefect A y x := by
  unfold pgDefect
  rw [add_comm x y]
  abel

@[simp]
lemma pgDefect_zero_left {n : ℕ} (A : Finset (PGPoint n)) (y : Fin n → ZMod 2) :
    pgDefect A 0 y = 0 := by
  simp [pgDefect, zmod2_add_self]

@[simp]
lemma pgDefect_zero_right {n : ℕ} (A : Finset (PGPoint n)) (x : Fin n → ZMod 2) :
    pgDefect A x 0 = 0 := by
  simp [pgDefect, zmod2_add_self]

@[simp]
lemma pgDefect_self {n : ℕ} (A : Finset (PGPoint n)) (x : Fin n → ZMod 2) :
    pgDefect A x x = 0 := by
  simp [pgDefect, vec_add_self, zmod2_add_self]

lemma pgDefect_add_left_self {n : ℕ} (A : Finset (PGPoint n)) (x y : Fin n → ZMod 2) :
    pgDefect A (x + y) y = pgDefect A x y := by
  unfold pgDefect
  rw [vec_add_cancel_right]
  abel

lemma pgDefect_add_right_self {n : ℕ} (A : Finset (PGPoint n)) (x y : Fin n → ZMod 2) :
    pgDefect A x (x + y) = pgDefect A x y := by
  rw [pgDefect_comm, add_comm x y, pgDefect_add_left_self, pgDefect_comm]

lemma pgDefect_symmDiff {n : ℕ} (A B : Finset (PGPoint n)) (x y : Fin n → ZMod 2) :
    pgDefect (symmDiff A B) x y = pgDefect A x y + pgDefect B x y := by
  unfold pgDefect
  rw [pgInd_symmDiff, pgInd_symmDiff, pgInd_symmDiff]
  abel

/-- The cocycle identity in `ZMod 2`:
`δ_A(x, a) + δ_A(x + a, b) + δ_A(x, a + b) = δ_A(a, b)`. -/
lemma pgDefect_cocycle {n : ℕ} (A : Finset (PGPoint n)) (x a b : Fin n → ZMod 2) :
    pgDefect A x a + pgDefect A (x + a) b + pgDefect A x (a + b) = pgDefect A a b := by
  unfold pgDefect
  rw [add_assoc x a b]
  have h1 : pgInd A (x + a) + pgInd A (x + a) = 0 := zmod2_add_self _
  have h2 : pgInd A x + pgInd A x = 0 := zmod2_add_self _
  have h3 : pgInd A (x + (a + b)) + pgInd A (x + (a + b)) = 0 := zmod2_add_self _
  calc
    (pgInd A (x + a) + pgInd A x + pgInd A a) +
        (pgInd A (x + (a + b)) + pgInd A (x + a) + pgInd A b) +
        (pgInd A (x + (a + b)) + pgInd A x + pgInd A (a + b)) =
      (pgInd A (x + a) + pgInd A (x + a)) + (pgInd A x + pgInd A x) +
        (pgInd A (x + (a + b)) + pgInd A (x + (a + b))) +
        (pgInd A (a + b) + pgInd A a + pgInd A b) := by abel
    _ = pgInd A (a + b) + pgInd A a + pgInd A b := by
      rw [h1, h2, h3, zero_add, zero_add, zero_add]

lemma rowSum_pgLineOfPair {n : ℕ} (A : Finset (PGPoint n))
    (p q : PGPoint n) (hpq : p ≠ q) :
    (pgHypergraph n).rowSum A (pgLineOfPair p q hpq) = pgDefect A p.1 q.1 := by
  rw [IndexedHypergraph.rowSum_apply, pgHypergraph_edge, pgLineOfPair_val]
  have hsum :
      ((({p, q, pgThirdPoint p q hpq} : Finset (PGPoint n)) ∩ A).card : ZMod 2) =
        ∑ r ∈ ({p, q, pgThirdPoint p q hpq} : Finset (PGPoint n)), pgInd A r.1 := by
    simp only [pgInd_coe]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
  have hp_notMem : p ∉ ({q, pgThirdPoint p q hpq} : Finset (PGPoint n)) := by
    simp [hpq, (pgThirdPoint_ne_left p q hpq).symm]
  rw [hsum, Finset.sum_insert hp_notMem, Finset.sum_pair (pgThirdPoint_ne_right p q hpq).symm]
  unfold pgDefect
  rw [← pgThirdPoint_val p q hpq, pgInd_coe, pgInd_coe, pgInd_coe]
  abel

lemma pgLineOfPair_mem_eonv_iff {n : ℕ} (A : Finset (PGPoint n))
    (p q : PGPoint n) (hpq : p ≠ q) :
    pgLineOfPair p q hpq ∈ (pgHypergraph n).eonv A ↔ pgDefect A p.1 q.1 = 1 := by
  rw [← IndexedHypergraph.vecSupport_rowSum, IndexedHypergraph.mem_vecSupport_iff_eq_one,
    rowSum_pgLineOfPair]

lemma pg_eonv_eq_empty_iff_forall_pgDefect_eq_zero {n : ℕ} (A : Finset (PGPoint n)) :
    (pgHypergraph n).eonv A = ∅ ↔ ∀ x y : Fin n → ZMod 2, pgDefect A x y = 0 := by
  constructor
  · intro h x y
    by_cases hx : x = 0
    · subst hx
      exact pgDefect_zero_left A y
    · by_cases hy : y = 0
      · subst hy
        exact pgDefect_zero_right A x
      · by_cases hxy : x = y
        · subst hxy
          exact pgDefect_self A x
        · have hpq : (⟨x, hx⟩ : PGPoint n) ≠ ⟨y, hy⟩ := fun h' ↦ hxy (congrArg Subtype.val h')
          have hnot : pgLineOfPair ⟨x, hx⟩ ⟨y, hy⟩ hpq ∉ (pgHypergraph n).eonv A := by simp [h]
          rw [pgLineOfPair_mem_eonv_iff] at hnot
          rcases zmod2_eq_zero_or_one (pgDefect A x y) with h0 | h1
          · exact h0
          · exact (hnot h1).elim
  · intro h
    ext L
    simp only [Finset.notMem_empty, iff_false]
    rcases L.2 with ⟨p, q, hpq, hL⟩
    have hL' : L = pgLineOfPair p q hpq := Subtype.ext hL
    rw [hL', pgLineOfPair_mem_eonv_iff, h p.1 q.1]
    decide

lemma pg_eonv_symmDiff_of_eonv_eq_empty {n : ℕ} (A H : Finset (PGPoint n))
    (hH : (pgHypergraph n).eonv H = ∅) :
    (pgHypergraph n).eonv (symmDiff A H) = (pgHypergraph n).eonv A := by
  have hH0 := (pg_eonv_eq_empty_iff_forall_pgDefect_eq_zero H).mp hH
  ext L
  rcases L.2 with ⟨p, q, hpq, hL⟩
  have hL' : L = pgLineOfPair p q hpq := Subtype.ext hL
  rw [hL', pgLineOfPair_mem_eonv_iff, pgLineOfPair_mem_eonv_iff, pgDefect_symmDiff, hH0, add_zero]

/-! ### Counting incident lines and odd lines in additive subsets -/

private lemma card_biUnion_erase_of_subset_incEdges {n : ℕ} (p : PGPoint n)
    (S : Finset (PGLine n)) (hS : S ⊆ (pgHypergraph n).incEdges p) :
    #(S.biUnion (fun L : PGLine n ↦ L.1.erase p)) = 2 * #S := by
  rw [Finset.card_biUnion]
  · have hcard : ∀ L ∈ S, #(L.1.erase p) = 2 := by
      intro L hL
      have hpL : p ∈ L.1 := by
        have := hS hL
        rwa [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at this
      rw [Finset.card_erase_of_mem hpL, card_pgLine_val]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (L₁.1.erase p) (L₂.1.erase p)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_erase.mp hq₁ with ⟨hqp, hqL₁⟩
    have hqL₂ : q ∈ L₂.1 := Finset.mem_of_mem_erase hq₂
    have hpL₁ : p ∈ L₁.1 := by
      have := hS hL₁
      rwa [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at this
    have hpL₂ : p ∈ L₂.1 := by
      have := hS hL₂
      rwa [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at this
    exact hne ((pgLine_eq_pgLineOfPair L₁ hpL₁ hqL₁ hqp.symm).trans
      (pgLine_eq_pgLineOfPair L₂ hpL₂ hqL₂ hqp.symm).symm)

/-- Every point `p` in `PG(n - 1, 2)` is incident to `2^(n - 1) - 1` lines. -/
theorem card_incEdges_pgHypergraph {n : ℕ} (p : PGPoint n) :
    #((pgHypergraph n).incEdges p) = 2 ^ (n - 1) - 1 := by
  have hbi :
      ((pgHypergraph n).incEdges p).biUnion (fun L : PGLine n ↦ L.1.erase p) =
        Finset.univ.erase p := by
    ext q
    simp only [Finset.mem_biUnion, IndexedHypergraph.mem_incEdges, pgHypergraph_edge,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨L, _, hqp, _⟩
      exact hqp
    · intro hqp
      refine ⟨pgLineOfPair p q hqp.symm, mem_pgLineOfPair_left p q hqp.symm, hqp,
        mem_pgLineOfPair_right p q hqp.symm⟩
  have hcard := card_biUnion_erase_of_subset_incEdges p ((pgHypergraph n).incEdges p) Subset.rfl
  rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, card_pgPoint] at hcard
  cases n with
  | zero => exact IsEmpty.elim' isEmpty_pgPoint_zero p
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

@[simp]
theorem pg_eonv_singleton {n : ℕ} (p : PGPoint n) :
    (pgHypergraph n).eonv {p} = (pgHypergraph n).incEdges p := by
  ext L
  simp only [IndexedHypergraph.mem_eonv, IndexedHypergraph.mem_incEdges, pgHypergraph_edge]
  by_cases hp : p ∈ L.1
  · rw [Finset.inter_singleton_of_mem hp, Finset.card_singleton]
    simp [hp, odd_one]
  · rw [Finset.inter_singleton_of_notMem hp, Finset.card_empty]
    simp [hp]

theorem card_pg_eonv_singleton {n : ℕ} (p : PGPoint n) :
    #((pgHypergraph n).eonv {p}) = 2 ^ (n - 1) - 1 := by
  rw [pg_eonv_singleton, card_incEdges_pgHypergraph]

/-- The set of projective lines in `PG(n - 1, 2)` all of whose points lie in `W`. -/
def pgLinesIn {n : ℕ} (W : Finset (Fin n → ZMod 2)) : Finset (PGLine n) :=
  Finset.univ.filter (fun L : PGLine n ↦ ∀ r ∈ L.1, r.1 ∈ W)

lemma pgLinesIn_def {n : ℕ} (W : Finset (Fin n → ZMod 2)) :
    pgLinesIn W = Finset.univ.filter (fun L : PGLine n ↦ ∀ r ∈ L.1, r.1 ∈ W) := by rfl

@[simp]
lemma mem_pgLinesIn {n : ℕ} (W : Finset (Fin n → ZMod 2)) (L : PGLine n) :
    L ∈ pgLinesIn W ↔ ∀ r ∈ L.1, r.1 ∈ W := by
  simp [pgLinesIn]

private lemma card_filter_pgDefect_eq_one_of_add_closed {n : ℕ}
    (A : Finset (PGPoint n)) (W : Finset (Fin n → ZMod 2))
    (hW : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) (p : PGPoint n) (hpW : p.1 ∈ W) :
    #(W.filter (fun x ↦ pgDefect A x p.1 = 1)) =
      2 * #(((pgHypergraph n).eonv A ∩ (pgHypergraph n).incEdges p) ∩ pgLinesIn W) := by
  set S := ((pgHypergraph n).eonv A ∩ (pgHypergraph n).incEdges p) ∩ pgLinesIn W
  have hS : S ⊆ (pgHypergraph n).incEdges p :=
    Finset.inter_subset_left.trans Finset.inter_subset_right
  rw [← card_biUnion_erase_of_subset_incEdges p S hS]
  have hmap :
      W.filter (fun x ↦ pgDefect A x p.1 = 1) =
        (S.biUnion (fun L : PGLine n ↦ L.1.erase p)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨hxW, hdef⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [pgDefect_zero_left] at hdef
        exact zero_ne_one hdef
      let q : PGPoint n := ⟨x, hx0⟩
      have hqp : q ≠ p := by
        intro h'
        have hval : x = p.1 := congrArg Subtype.val h'
        rw [hval, pgDefect_self] at hdef
        exact zero_ne_one hdef
      refine ⟨q, ⟨pgLineOfPair p q hqp.symm, ?_, hqp, mem_pgLineOfPair_right p q hqp.symm⟩, rfl⟩
      simp only [S, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge,
        mem_pgLinesIn]
      refine ⟨⟨?_, mem_pgLineOfPair_left p q hqp.symm⟩, ?_⟩
      · rw [pgLineOfPair_mem_eonv_iff, pgDefect_comm]
        exact hdef
      · intro r hr
        rw [pgLineOfPair_val] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact hpW
        · exact hxW
        · exact hW p.1 hpW x hxW
    · rintro ⟨q, ⟨L, hLS, hqp, hqL⟩, rfl⟩
      simp only [S, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge,
        mem_pgLinesIn] at hLS
      rcases hLS with ⟨⟨hLeonv, hpL⟩, hLW⟩
      have hLpair : L = pgLineOfPair p q hqp.symm := pgLine_eq_pgLineOfPair L hpL hqL hqp.symm
      rw [hLpair, pgLineOfPair_mem_eonv_iff, pgDefect_comm] at hLeonv
      exact ⟨hLW q hqL, hLeonv⟩
  rw [hmap, Finset.card_map]

lemma card_eonv_inter_pgLinesIn_ge {n : ℕ}
    (A : Finset (PGPoint n)) (W : Finset (Fin n → ZMod 2))
    (hW : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W)
    {L₀ : PGLine n} (hL₀ : L₀ ∈ (pgHypergraph n).eonv A ∩ pgLinesIn W) :
    #W / 2 - 1 ≤ #((pgHypergraph n).eonv A ∩ pgLinesIn W) := by
  have hL₀inW : L₀ ∈ pgLinesIn W := (Finset.mem_inter.mp hL₀).2
  rcases Finset.mem_inter.mp hL₀ with ⟨hL₀eonv, hL₀W⟩
  rw [mem_pgLinesIn] at hL₀W
  rcases L₀.2 with ⟨p, q, hpq, hL₀eq⟩
  let r := pgThirdPoint p q hpq
  have hL₀pair : L₀ = pgLineOfPair p q hpq := Subtype.ext hL₀eq
  have hpL₀ : p ∈ L₀.1 := by simp [hL₀eq]
  have hqL₀ : q ∈ L₀.1 := by simp [hL₀eq]
  have hrL₀ : r ∈ L₀.1 := by simp [hL₀eq, r]
  have hpW : p.1 ∈ W := hL₀W p hpL₀
  have hqW : q.1 ∈ W := hL₀W q hqL₀
  have hrW : r.1 ∈ W := hL₀W r hrL₀
  have hdef_pq : pgDefect A p.1 q.1 = 1 := by
    rwa [hL₀pair, pgLineOfPair_mem_eonv_iff] at hL₀eonv
  set Sp := ((pgHypergraph n).eonv A ∩ (pgHypergraph n).incEdges p) ∩ pgLinesIn W
  set Sq := ((pgHypergraph n).eonv A ∩ (pgHypergraph n).incEdges q) ∩ pgLinesIn W
  set Sr := ((pgHypergraph n).eonv A ∩ (pgHypergraph n).incEdges r) ∩ pgLinesIn W
  set Dp := W.filter (fun x ↦ pgDefect A x p.1 = 1)
  set Dq := W.filter (fun x ↦ pgDefect A x q.1 = 1)
  set Dr := W.filter (fun x ↦ pgDefect A x r.1 = 1)
  have hDp : #Dp = 2 * #Sp := card_filter_pgDefect_eq_one_of_add_closed A W hW p hpW
  have hDq : #Dq = 2 * #Sq := card_filter_pgDefect_eq_one_of_add_closed A W hW q hqW
  have hDr : #Dr = 2 * #Sr := card_filter_pgDefect_eq_one_of_add_closed A W hW r hrW
  set Dq' := W.filter (fun x ↦ pgDefect A (x + p.1) q.1 = 1)
  have hDq' : #Dq' = #Dq := by
    refine Finset.card_bij (fun x _ ↦ x + p.1) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxW, hdef⟩
      exact Finset.mem_filter.mpr ⟨hW x hxW p.1 hpW, hdef⟩
    · intro x₁ _ x₂ _ h
      calc
        x₁ = (x₁ + p.1) + p.1 := (vec_add_cancel_right x₁ p.1).symm
        _ = (x₂ + p.1) + p.1 := by rw [h]
        _ = x₂ := vec_add_cancel_right x₂ p.1
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyW, hdef⟩
      refine ⟨y + p.1, Finset.mem_filter.mpr ⟨hW y hyW p.1 hpW, ?_⟩, vec_add_cancel_right y p.1⟩
      rwa [vec_add_cancel_right]
  have hsum_ge : #W + 2 ≤ #Dp + #Dq' + #Dr := by
    have hcard_filter : ∀ (P : (Fin n → ZMod 2) → Prop) [DecidablePred P],
        #(W.filter P) = ∑ x ∈ W, (if P x then 1 else 0) := by
      intro P _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_filter, hcard_filter, hcard_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hq_val :
        (if pgDefect A q.1 p.1 = 1 then 1 else 0) +
          (if pgDefect A (q.1 + p.1) q.1 = 1 then 1 else 0) +
          (if pgDefect A q.1 r.1 = 1 then 1 else 0) = 3 := by
      have h1 : pgDefect A q.1 p.1 = 1 := by rwa [pgDefect_comm]
      have h2 : pgDefect A (q.1 + p.1) q.1 = 1 := by
        rwa [add_comm q.1 p.1, pgDefect_add_left_self]
      have h3 : pgDefect A q.1 r.1 = 1 := by
        change pgDefect A q.1 (p.1 + q.1) = 1
        rwa [add_comm p.1 q.1, pgDefect_add_right_self, pgDefect_comm]
      simp [h1, h2, h3]
    have hall_ge : ∀ x ∈ W, 1 ≤
        (if pgDefect A x p.1 = 1 then 1 else 0) +
          (if pgDefect A (x + p.1) q.1 = 1 then 1 else 0) +
          (if pgDefect A x r.1 = 1 then 1 else 0) := by
      intro x _
      have hcoc := pgDefect_cocycle A x p.1 q.1
      change pgDefect A x p.1 + pgDefect A (x + p.1) q.1 + pgDefect A x r.1 = pgDefect A p.1 q.1
        at hcoc
      rw [hdef_pq] at hcoc
      rcases zmod2_eq_zero_or_one (pgDefect A x p.1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (pgDefect A (x + p.1) q.1) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (pgDefect A x r.1) with h3 | h3
      · rw [h1, h2, h3] at hcoc
        exact absurd hcoc (by decide)
      all_goals simp [h1, h2, h3]
    rw [← Finset.add_sum_erase W _ hqW, hq_val]
    have herase : #(W.erase q.1) ≤
        ∑ x ∈ W.erase q.1,
          ((if pgDefect A x p.1 = 1 then 1 else 0) +
            (if pgDefect A (x + p.1) q.1 = 1 then 1 else 0) +
            (if pgDefect A x r.1 = 1 then 1 else 0)) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun x hx ↦ hall_ge x (Finset.mem_of_mem_erase hx))
    have hWcard : #(W.erase q.1) + 1 = #W := Finset.card_erase_add_one hqW
    omega
  rw [hDq', hDp, hDq, hDr] at hsum_ge
  have hL₀Sp : L₀ ∈ Sp := by simp [Sp, hL₀eonv, hpL₀, hL₀inW]
  have hL₀Sq : L₀ ∈ Sq := by simp [Sq, hL₀eonv, hqL₀, hL₀inW]
  have hL₀Sr : L₀ ∈ Sr := by simp [Sr, hL₀eonv, hrL₀, hL₀inW]
  have hdisj_pq : Disjoint (Sp.erase L₀) (Sq.erase L₀) := by
    rw [Finset.disjoint_left]
    intro L hLp hLq
    rcases Finset.mem_erase.mp hLp with ⟨hLne, hLp'⟩
    have hLq' := Finset.mem_of_mem_erase hLq
    have hpL : p ∈ L.1 := by
      simp only [Sp, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hLp'
      exact hLp'.1.2
    have hqL : q ∈ L.1 := by
      simp only [Sq, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hLq'
      exact hLq'.1.2
    exact hLne ((pgLine_eq_pgLineOfPair L hpL hqL hpq).trans hL₀pair.symm)
  have hdisj_pqr : Disjoint (Sp.erase L₀ ∪ Sq.erase L₀) (Sr.erase L₀) := by
    rw [Finset.disjoint_left]
    intro L hLpq hLr
    rcases Finset.mem_erase.mp hLr with ⟨hLne, hLr'⟩
    have hrL : r ∈ L.1 := by
      simp only [Sr, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hLr'
      exact hLr'.1.2
    rcases Finset.mem_union.mp hLpq with hLp | hLq
    · have hLp' := Finset.mem_of_mem_erase hLp
      have hpL : p ∈ L.1 := by
        simp only [Sp, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hLp'
        exact hLp'.1.2
      have hpr : p ≠ r := (pgThirdPoint_ne_left p q hpq).symm
      exact hLne ((pgLine_eq_pgLineOfPair L hpL hrL hpr).trans
        (pgLine_eq_pgLineOfPair L₀ hpL₀ hrL₀ hpr).symm)
    · have hLq' := Finset.mem_of_mem_erase hLq
      have hqL : q ∈ L.1 := by
        simp only [Sq, Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hLq'
        exact hLq'.1.2
      have hqr : q ≠ r := (pgThirdPoint_ne_right p q hpq).symm
      exact hLne ((pgLine_eq_pgLineOfPair L hqL hrL hqr).trans
        (pgLine_eq_pgLineOfPair L₀ hqL₀ hrL₀ hqr).symm)
  have hsub :
      (Sp.erase L₀ ∪ Sq.erase L₀) ∪ Sr.erase L₀ ⊆
        ((pgHypergraph n).eonv A ∩ pgLinesIn W).erase L₀ := by
    intro L hL
    simp only [Sp, Sq, Sr, Finset.mem_union, Finset.mem_erase, Finset.mem_inter] at hL ⊢
    rcases hL with (⟨hne, ⟨h1, _⟩, h2⟩ | ⟨hne, ⟨h1, _⟩, h2⟩) | ⟨hne, ⟨h1, _⟩, h2⟩
    · exact ⟨hne, h1, h2⟩
    · exact ⟨hne, h1, h2⟩
    · exact ⟨hne, h1, h2⟩
  have hcard_sub := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj_pqr, Finset.card_union_of_disjoint hdisj_pq,
    Finset.card_erase_of_mem hL₀Sp, Finset.card_erase_of_mem hL₀Sq,
    Finset.card_erase_of_mem hL₀Sr, Finset.card_erase_of_mem hL₀] at hcard_sub
  have hSp1 : 1 ≤ #Sp := Finset.card_pos.mpr ⟨L₀, hL₀Sp⟩
  have hSq1 : 1 ≤ #Sq := Finset.card_pos.mpr ⟨L₀, hL₀Sq⟩
  have hSr1 : 1 ≤ #Sr := Finset.card_pos.mpr ⟨L₀, hL₀Sr⟩
  have hL₀1 : 1 ≤ #((pgHypergraph n).eonv A ∩ pgLinesIn W) := Finset.card_pos.mpr ⟨L₀, hL₀⟩
  omega

/-- **Theorem 2.9(2) (lower bound)** (Subsection 2.2, p. 5, line 256):
If `A` is a set of points in `PG(n - 1, 2)` with `|eonv(A)| > 0`, then
`|eonv(A)| ≥ 2^(n - 1) - 1`. -/
theorem pg_card_eonv_ge_of_pos {n : ℕ} (A : Finset (PGPoint n))
    (h : 0 < #((pgHypergraph n).eonv A)) :
    2 ^ (n - 1) - 1 ≤ #((pgHypergraph n).eonv A) := by
  rcases Finset.card_pos.mp h with ⟨L₀, hL₀⟩
  have huniv : pgLinesIn (Finset.univ : Finset (Fin n → ZMod 2)) = Finset.univ := by
    ext L
    simp [pgLinesIn]
  have hL₀' : L₀ ∈ (pgHypergraph n).eonv A ∩ pgLinesIn (Finset.univ : Finset (Fin n → ZMod 2)) := by
    simp [huniv, hL₀]
  have hge := card_eonv_inter_pgLinesIn_ge A Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _) hL₀'
  rw [huniv, Finset.inter_univ, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hge
  cases n with
  | zero => exact IsEmpty.elim' isEmpty_pgPoint_zero L₀.2.choose
  | succ m =>
    have hpow : 2 ^ (m + 1) / 2 = 2 ^ m := by
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    simpa [hpow] using hge

/-! ### Hyperovals, affine hyperplane complements, and Theorem 2.9(1) -/

/-- A *hyperoval* in `PG(n - 1, 2)` is a nonempty set of points `H` that intersects every line of
`PG(n - 1, 2)` in `0` or `2` points (Baartmans–Landjev–Tonchev 1996, Lemma 3.1; Subsection 2.2,
p. 5, lines 255–258). -/
def IsPGHyperoval {n : ℕ} (H : Finset (PGPoint n)) : Prop :=
  H.Nonempty ∧
    ∀ L : PGLine n, #((pgHypergraph n).edge L ∩ H) = 0 ∨ #((pgHypergraph n).edge L ∩ H) = 2

lemma isPGHyperoval_def {n : ℕ} (H : Finset (PGPoint n)) :
    IsPGHyperoval H =
      (H.Nonempty ∧
        ∀ L : PGLine n, #((pgHypergraph n).edge L ∩ H) = 0 ∨ #((pgHypergraph n).edge L ∩ H) = 2) :=
  by rfl

@[simp]
lemma isPGHyperoval_iff {n : ℕ} (H : Finset (PGPoint n)) :
    IsPGHyperoval H ↔
      H.Nonempty ∧
        ∀ L : PGLine n, #((pgHypergraph n).edge L ∩ H) = 0 ∨ #((pgHypergraph n).edge L ∩ H) = 2 :=
  by rfl

theorem isPGHyperoval_iff_nonempty_and_eonv_eq_empty {n : ℕ} (H : Finset (PGPoint n)) :
    IsPGHyperoval H ↔ H.Nonempty ∧ (pgHypergraph n).eonv H = ∅ := by
  rw [isPGHyperoval_iff, Finset.eq_empty_iff_forall_notMem]
  refine and_congr_right' (forall_congr' fun L ↦ ?_)
  rw [IndexedHypergraph.mem_eonv, pgHypergraph_edge]
  have hle : #(L.1 ∩ H) ≤ 3 := by
    calc
      #(L.1 ∩ H) ≤ #(L.1) := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := card_pgLine_val L
  generalize #(L.1 ∩ H) = k at hle ⊢
  interval_cases k <;> decide

/-- **Theorem 2.9(1)** (Subsection 2.2, p. 5, line 255):
Let `A` be a set of points in `PG(n - 1, 2)`. Then `|eonv(A)| = 0` if and only if `A = ∅` or `A`
is a hyperoval. -/
theorem pg_eonv_eq_empty_iff {n : ℕ} (A : Finset (PGPoint n)) :
    #((pgHypergraph n).eonv A) = 0 ↔ A = ∅ ∨ IsPGHyperoval A := by
  rw [Finset.card_eq_zero, isPGHyperoval_iff_nonempty_and_eonv_eq_empty]
  by_cases hA : A = ∅
  · subst hA
    simp
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    simp [hA, hne]

theorem pg_empty_or_isPGHyperoval_of_card_eonv_eq_zero {n : ℕ} (A : Finset (PGPoint n))
    (h : #((pgHypergraph n).eonv A) = 0) :
    A = ∅ ∨ IsPGHyperoval A :=
  (pg_eonv_eq_empty_iff A).mp h

/-- For a vector `w : Fin n → ZMod 2`, the affine hyperplane complement
`{p ∈ PG(n - 1, 2) | w ⬝ᵥ p = 1}`. -/
def affineHyperovalVec {n : ℕ} (w : Fin n → ZMod 2) : Finset (PGPoint n) :=
  Finset.univ.filter (fun p : PGPoint n ↦ w ⬝ᵥ p.1 = 1)

/-- For a nonzero vector `w : PGPoint n`, the hyperoval `affineHyperoval w = {p | w ⬝ᵥ p = 1}`. -/
def affineHyperoval {n : ℕ} (w : PGPoint n) : Finset (PGPoint n) :=
  affineHyperovalVec w.1

lemma affineHyperoval_def {n : ℕ} (w : PGPoint n) :
    affineHyperoval w = affineHyperovalVec w.1 := by rfl

@[simp]
lemma mem_affineHyperovalVec {n : ℕ} (w : Fin n → ZMod 2) (p : PGPoint n) :
    p ∈ affineHyperovalVec w ↔ w ⬝ᵥ p.1 = 1 := by
  simp [affineHyperovalVec]

@[simp]
lemma mem_affineHyperoval {n : ℕ} (w : PGPoint n) (p : PGPoint n) :
    p ∈ affineHyperoval w ↔ w.1 ⬝ᵥ p.1 = 1 := by
  simp [affineHyperoval, affineHyperovalVec]

@[simp]
lemma affineHyperovalVec_zero (n : ℕ) :
    affineHyperovalVec (0 : Fin n → ZMod 2) = ∅ := by
  ext p
  simp

@[simp]
lemma pgInd_affineHyperovalVec {n : ℕ} (w x : Fin n → ZMod 2) :
    pgInd (affineHyperovalVec w) x = w ⬝ᵥ x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · let p : PGPoint n := ⟨x, hx⟩
    change pgInd (affineHyperovalVec w) p.1 = w ⬝ᵥ p.1
    rw [pgInd_coe]
    simp only [mem_affineHyperovalVec]
    rcases zmod2_eq_zero_or_one (w ⬝ᵥ p.1) with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp]
lemma pgDefect_affineHyperovalVec {n : ℕ} (w x y : Fin n → ZMod 2) :
    pgDefect (affineHyperovalVec w) x y = 0 := by
  unfold pgDefect
  rw [pgInd_affineHyperovalVec, pgInd_affineHyperovalVec, pgInd_affineHyperovalVec, dotProduct_add]
  have h1 : w ⬝ᵥ x + w ⬝ᵥ x = 0 := zmod2_add_self _
  have h2 : w ⬝ᵥ y + w ⬝ᵥ y = 0 := zmod2_add_self _
  calc
    (w ⬝ᵥ x + w ⬝ᵥ y) + w ⬝ᵥ x + w ⬝ᵥ y = (w ⬝ᵥ x + w ⬝ᵥ x) + (w ⬝ᵥ y + w ⬝ᵥ y) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

@[simp]
lemma pg_eonv_affineHyperovalVec {n : ℕ} (w : Fin n → ZMod 2) :
    (pgHypergraph n).eonv (affineHyperovalVec w) = ∅ :=
  (pg_eonv_eq_empty_iff_forall_pgDefect_eq_zero _).mpr (pgDefect_affineHyperovalVec w)

@[simp]
lemma pg_eonv_affineHyperoval {n : ℕ} (w : PGPoint n) :
    (pgHypergraph n).eonv (affineHyperoval w) = ∅ :=
  pg_eonv_affineHyperovalVec w.1

lemma affineHyperovalVec_add {n : ℕ} (w₁ w₂ : Fin n → ZMod 2) :
    affineHyperovalVec (w₁ + w₂) = symmDiff (affineHyperovalVec w₁) (affineHyperovalVec w₂) := by
  ext p
  have h :
      pgInd (affineHyperovalVec (w₁ + w₂)) p.1 =
        pgInd (symmDiff (affineHyperovalVec w₁) (affineHyperovalVec w₂)) p.1 := by
    rw [pgInd_symmDiff, pgInd_affineHyperovalVec, pgInd_affineHyperovalVec,
      pgInd_affineHyperovalVec, add_dotProduct]
  rw [pgInd_coe, pgInd_coe] at h
  by_cases h1 : p ∈ affineHyperovalVec (w₁ + w₂) <;>
    by_cases h2 : p ∈ symmDiff (affineHyperovalVec w₁) (affineHyperovalVec w₂) <;>
    simp_all

private lemma single_dotProduct_one {n : ℕ} (i : Fin n) (v : Fin n → ZMod 2) :
    (Pi.single i (1 : ZMod 2)) ⬝ᵥ v = v i := by
  simp [dotProduct, Pi.single_apply]

lemma card_filter_dotProduct_eq {n : ℕ}
    (U : Finset (Fin n → ZMod 2)) (hU : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U)
    {q e : Fin n → ZMod 2} (heU : e ∈ U) (heq : e ⬝ᵥ q = 1) :
    2 * #(U.filter (fun w ↦ w ⬝ᵥ q = 0)) = #U ∧
      2 * #(U.filter (fun w ↦ w ⬝ᵥ q = 1)) = #U := by
  set U₀ := U.filter (fun w ↦ w ⬝ᵥ q = 0)
  set U₁ := U.filter (fun w ↦ w ⬝ᵥ q = 1)
  have hbij : #U₀ = #U₁ := by
    refine Finset.card_bij (fun w _ ↦ w + e) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwU, hw0⟩
      refine Finset.mem_filter.mpr ⟨hU w hwU e heU, ?_⟩
      rw [add_dotProduct, hw0, heq, zero_add]
    · intro w₁ _ w₂ _ h
      calc
        w₁ = (w₁ + e) + e := (vec_add_cancel_right w₁ e).symm
        _ = (w₂ + e) + e := by rw [h]
        _ = w₂ := vec_add_cancel_right w₂ e
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwU, hw1⟩
      refine ⟨w + e, Finset.mem_filter.mpr ⟨hU w hwU e heU, ?_⟩, vec_add_cancel_right w e⟩
      rw [add_dotProduct, hw1, heq, zmod2_add_self]
  have hunion : U₀ ∪ U₁ = U := by
    ext w
    rcases zmod2_eq_zero_or_one (w ⬝ᵥ q) with h0 | h1
    · simp [U₀, U₁, h0]
    · simp [U₀, U₁, h1]
  have hdisj : Disjoint U₀ U₁ := by
    rw [Finset.disjoint_left]
    intro w hw₀ hw₁
    have h0 := (Finset.mem_filter.mp hw₀).2
    have h1 := (Finset.mem_filter.mp hw₁).2
    exact zero_ne_one (h0.symm.trans h1)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  omega

lemma card_univ_filter_dotProduct_eq {n : ℕ} (p : PGPoint n) :
    #(Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ p.1 ⬝ᵥ x = 0)) = 2 ^ (n - 1) ∧
      #(Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ p.1 ⬝ᵥ x = 1)) = 2 ^ (n - 1) := by
  rcases exists_apply_eq_one_of_ne_zero p.2 with ⟨i₀, hi₀⟩
  let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have he₀ : e₀ ⬝ᵥ p.1 = 1 := by
    rw [single_dotProduct_one, hi₀]
  have h := card_filter_dotProduct_eq Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _)
    (Finset.mem_univ e₀) he₀
  have hcomm0 :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ p.1 ⬝ᵥ x = 0)) =
        Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ⬝ᵥ p.1 = 0) := by
    ext x
    simp [dotProduct_comm]
  have hcomm1 :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ p.1 ⬝ᵥ x = 1)) =
        Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ⬝ᵥ p.1 = 1) := by
    ext x
    simp [dotProduct_comm]
  rw [hcomm0, hcomm1]
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  cases n with
  | zero => exact IsEmpty.elim' isEmpty_pgPoint_zero p
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

@[simp]
theorem card_affineHyperoval {n : ℕ} (w : PGPoint n) :
    #(affineHyperoval w) = 2 ^ (n - 1) := by
  have hmap :
      (affineHyperoval w).map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ w.1 ⬝ᵥ x = 1) := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_affineHyperoval,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      exact ⟨⟨x, hx0⟩, hx, rfl⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
    (card_univ_filter_dotProduct_eq w).2]

theorem isPGHyperoval_affineHyperoval {n : ℕ} (w : PGPoint n) :
    IsPGHyperoval (affineHyperoval w) := by
  rw [isPGHyperoval_iff_nonempty_and_eonv_eq_empty]
  refine ⟨?_, pg_eonv_affineHyperoval w⟩
  rw [← Finset.card_pos, card_affineHyperoval]
  exact Nat.two_pow_pos (n - 1)

end

end Papers.arxiv_2210_06733
