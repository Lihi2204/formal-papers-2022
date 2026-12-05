module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Basic

/-!
# Ladder Graphs and Walk Width

Finite, one-sided, and two-sided square and triangular ladder graphs together with local
finiteness instances, explicit neighbor sets, and the horizontal span (width) of a walk under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.finiteLadderGraph`, `Papers.arxiv_2207_00539.oneSidedPathGraph`,
  `Papers.arxiv_2207_00539.twoSidedPathGraph`,
  `Papers.arxiv_2207_00539.oneSidedPathGraphIsoPos`,
  `Papers.arxiv_2207_00539.oneSidedSquareLadder`,
  `Papers.arxiv_2207_00539.twoSidedSquareLadder`:
  finite, one-sided, and two-sided square ladder graphs `L_n`, `L*_∞`, `L_∞`.
* `Papers.arxiv_2207_00539.TriVertex`, `Papers.arxiv_2207_00539.triangularLadder`,
  `Papers.arxiv_2207_00539.OneSidedTriVertex`,
  `Papers.arxiv_2207_00539.oneSidedTriangularLadder`,
  `Papers.arxiv_2207_00539.narrowCorner`, `Papers.arxiv_2207_00539.wideCorner`,
  `Papers.arxiv_2207_00539.triOrigin`:
  triangular ladders `Δ_∞` and `Δ*_∞` and their distinguished vertices.
* `Papers.arxiv_2207_00539.walkMinX`, `Papers.arxiv_2207_00539.walkMaxX`,
  `Papers.arxiv_2207_00539.walkWidth`: horizontal span (width) of a walk.

## Source correspondence

Corresponds to Sections 2.1, 2.3.1, and 2.4.1 of Klotz and Sullivan (`arXiv:2207.00539v1`),
including Figure `figure:one-sided-triangle` and Figure `figure:one-sided-ladder-base-weight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00539

/-! ### 1. Ladder Graphs -/

/-- The finite square ladder graph `L_n = P_2 □ P_n`. -/
def finiteLadderGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n

theorem finiteLadderGraph_def (n : ℕ) :
    finiteLadderGraph n = SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n := by rfl

/-- The one-sided infinite path graph `P*_∞` indexed by `ℕ`. -/
def oneSidedPathGraph : SimpleGraph ℕ where
  Adj a b := a + 1 = b ∨ b + 1 = a
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by omega

/-- The two-sided infinite path graph `P_∞` on `ℤ`. -/
def twoSidedPathGraph : SimpleGraph ℤ where
  Adj a b := Int.natAbs (a - b) = 1
  symm.symm a b h := by
    have : b - a = -(a - b) := by omega
    rw [this, Int.natAbs_neg]; exact h
  loopless.irrefl a h := by simp at h

@[simp] lemma oneSidedPathGraph_adj {a b : ℕ} :
    oneSidedPathGraph.Adj a b ↔ a + 1 = b ∨ b + 1 = a := by rfl

@[simp] lemma twoSidedPathGraph_adj {a b : ℤ} :
    twoSidedPathGraph.Adj a b ↔ Int.natAbs (a - b) = 1 := by rfl

/-- Decidability of adjacency in `oneSidedPathGraph`. -/
instance instDecidableRelOneSidedPathGraphAdj : DecidableRel oneSidedPathGraph.Adj :=
  fun a b ↦ inferInstanceAs <| Decidable (a + 1 = b ∨ b + 1 = a)

/-- Decidability of adjacency in `twoSidedPathGraph`. -/
instance instDecidableRelTwoSidedPathGraphAdj : DecidableRel twoSidedPathGraph.Adj :=
  fun a b ↦ inferInstanceAs <| Decidable (Int.natAbs (a - b) = 1)

/-- Graph isomorphism identifying `oneSidedPathGraph` on `ℕ` with the induced subgraph of
`twoSidedPathGraph` on `{a : ℤ | 0 < a}` via `k ↦ k + 1`. -/
def oneSidedPathGraphIsoPos :
    oneSidedPathGraph ≃g twoSidedPathGraph.induce {a : ℤ | 0 < a} where
  toFun k := ⟨(k : ℤ) + 1, by dsimp; omega⟩
  invFun a := (a.1 - 1).toNat
  left_inv k := by dsimp; omega
  right_inv a := by ext; dsimp; have : 0 < a.1 := a.2; omega
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, twoSidedPathGraph_adj,
      oneSidedPathGraph_adj]; omega

@[simp] lemma oneSidedPathGraphIsoPos_coe (k : ℕ) :
    (oneSidedPathGraphIsoPos k).1 = (k : ℤ) + 1 := by rfl

@[simp] lemma oneSidedPathGraphIsoPos_symm (a : {a : ℤ | 0 < a}) :
    oneSidedPathGraphIsoPos.symm a = (a.1 - 1).toNat := by rfl

/-- The one-sided infinite square ladder graph `L*_∞ = P_2 □ P*_∞`. -/
@[expose] def oneSidedSquareLadder : SimpleGraph (Fin 2 × ℕ) :=
  SimpleGraph.pathGraph 2 □ oneSidedPathGraph

theorem oneSidedSquareLadder_def :
    oneSidedSquareLadder = SimpleGraph.pathGraph 2 □ oneSidedPathGraph := by rfl

/-- The two-sided infinite square ladder graph `L_∞ = P_2 □ P_∞`. -/
@[expose] def twoSidedSquareLadder : SimpleGraph (Fin 2 × ℤ) :=
  SimpleGraph.pathGraph 2 □ twoSidedPathGraph

theorem twoSidedSquareLadder_def :
    twoSidedSquareLadder = SimpleGraph.pathGraph 2 □ twoSidedPathGraph := by rfl

/-- Vertices of the two-sided triangular ladder `Δ_∞`: `(a, b) ∈ ℤ × Fin 2` with `a + b` even. -/
abbrev TriVertex : Type := {p : ℤ × Fin 2 // Even (p.1 + (p.2 : ℤ))}

/-- The two-sided triangular ladder graph `Δ_∞`. -/
def triangularLadder : SimpleGraph TriVertex where
  Adj u v :=
    (Int.natAbs (u.1.1 - v.1.1) = 1 ∧ u.1.2 ≠ v.1.2) ∨
      (u.1.2 = v.1.2 ∧ Int.natAbs (u.1.1 - v.1.1) = 2)
  symm.symm u v h := by
    have hab : Int.natAbs (v.1.1 - u.1.1) = Int.natAbs (u.1.1 - v.1.1) := by
      rw [show v.1.1 - u.1.1 = -(u.1.1 - v.1.1) by omega, Int.natAbs_neg]
    exact h.imp (fun ⟨h1, h2⟩ ↦ ⟨hab ▸ h1, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, hab ▸ h2⟩)
  loopless.irrefl u h := h.elim (fun ⟨h1, _⟩ ↦ by simp at h1) (fun ⟨_, h2⟩ ↦ by simp at h2)

@[simp] lemma triangularLadder_adj {u v : TriVertex} :
    triangularLadder.Adj u v ↔
      (Int.natAbs (u.1.1 - v.1.1) = 1 ∧ u.1.2 ≠ v.1.2) ∨
        (u.1.2 = v.1.2 ∧ Int.natAbs (u.1.1 - v.1.1) = 2) := by rfl

/-- Vertices of the one-sided triangular ladder `Δ*_∞`, with `x`-coordinate `≥ 0`. -/
abbrev OneSidedTriVertex : Type := {v : TriVertex // 0 ≤ v.1.1}

/-- The one-sided triangular ladder graph `Δ*_∞`. -/
def oneSidedTriangularLadder : SimpleGraph OneSidedTriVertex :=
  triangularLadder.induce {v : TriVertex | 0 ≤ v.1.1}

theorem oneSidedTriangularLadder_def :
    oneSidedTriangularLadder = triangularLadder.induce {v : TriVertex | 0 ≤ v.1.1} := by rfl

@[simp] lemma oneSidedTriangularLadder_adj {u v : OneSidedTriVertex} :
    oneSidedTriangularLadder.Adj u v ↔ triangularLadder.Adj u.1 v.1 := by rfl

/-- The narrow corner `(0, 0)` of `Δ*_∞`. -/
def narrowCorner : OneSidedTriVertex := ⟨⟨(0, 0), ⟨0, by decide⟩⟩, le_rfl⟩

/-- The wide corner `(1, 1)` of `Δ*_∞`. -/
def wideCorner : OneSidedTriVertex := ⟨⟨(1, 1), ⟨1, by decide⟩⟩, by decide⟩

/-- The origin vertex `(0, 0)` of the two-sided triangular ladder `Δ_∞`. -/
def triOrigin : TriVertex := ⟨(0, 0), ⟨0, rfl⟩⟩

@[simp] lemma narrowCorner_val : narrowCorner.1.1 = (0, 0) := by rfl
@[simp] lemma wideCorner_val : wideCorner.1.1 = (1, 1) := by rfl
@[simp] lemma triOrigin_val : triOrigin.1 = (0, 0) := by rfl

/-- The `x`-coordinate projection on `oneSidedSquareLadder`. -/
def oneSidedSquareXCoord (v : Fin 2 × ℕ) : ℤ := (v.2 : ℤ)

theorem oneSidedSquareXCoord_def : oneSidedSquareXCoord = fun v ↦ (v.2 : ℤ) := by rfl

@[simp] lemma oneSidedSquareXCoord_apply (v : Fin 2 × ℕ) :
    oneSidedSquareXCoord v = (v.2 : ℤ) := by rfl

/-- The `x`-coordinate projection on `twoSidedSquareLadder`. -/
def twoSidedSquareXCoord (v : Fin 2 × ℤ) : ℤ := v.2

theorem twoSidedSquareXCoord_def : twoSidedSquareXCoord = Prod.snd := by rfl

@[simp] lemma twoSidedSquareXCoord_apply (v : Fin 2 × ℤ) :
    twoSidedSquareXCoord v = v.2 := by rfl

lemma oneSidedSquareXCoord_lipschitz (a b : Fin 2 × ℕ) (h : oneSidedSquareLadder.Adj a b) :
    Int.natAbs (oneSidedSquareXCoord a - oneSidedSquareXCoord b) ≤ 1 := by
  simp only [oneSidedSquareLadder, SimpleGraph.boxProd_adj, oneSidedPathGraph_adj,
    oneSidedSquareXCoord] at h ⊢; omega

lemma twoSidedSquareXCoord_lipschitz (a b : Fin 2 × ℤ) (h : twoSidedSquareLadder.Adj a b) :
    Int.natAbs (twoSidedSquareXCoord a - twoSidedSquareXCoord b) ≤ 1 := by
  simp only [twoSidedSquareLadder, SimpleGraph.boxProd_adj, twoSidedPathGraph_adj,
    twoSidedSquareXCoord] at h ⊢; omega

/-- The occupied left wall `{(0, 0), (1, 0)}` modeling `\underline{L}*_∞` on
`oneSidedSquareLadder` starting at `(0, 1)`. -/
def biasedWall : Finset (Fin 2 × ℕ) := {(0, 0), (1, 0)}

theorem biasedWall_def : biasedWall = {(0, 0), (1, 0)} := by rfl

@[simp] lemma mem_biasedWall_iff {v : Fin 2 × ℕ} : v ∈ biasedWall ↔ v.2 = 0 := by
  rcases v with ⟨r, n⟩; fin_cases r <;> simp [biasedWall]

/-! ### 2. Decidability, Local Finiteness, and Neighbor Finsets -/

/-- Decidability of adjacency in `oneSidedSquareLadder`. -/
instance instDecidableRelOneSidedSquareLadderAdj : DecidableRel oneSidedSquareLadder.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    ((SimpleGraph.pathGraph 2).Adj u.1 v.1 ∧ u.2 = v.2 ∨
      oneSidedPathGraph.Adj u.2 v.2 ∧ u.1 = v.1)

/-- Decidability of adjacency in `twoSidedSquareLadder`. -/
instance instDecidableRelTwoSidedSquareLadderAdj : DecidableRel twoSidedSquareLadder.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    ((SimpleGraph.pathGraph 2).Adj u.1 v.1 ∧ u.2 = v.2 ∨
      twoSidedPathGraph.Adj u.2 v.2 ∧ u.1 = v.1)

/-- Decidability of adjacency in `triangularLadder`. -/
instance instDecidableRelTriangularLadderAdj : DecidableRel triangularLadder.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    ((Int.natAbs (u.1.1 - v.1.1) = 1 ∧ u.1.2 ≠ v.1.2) ∨
      (u.1.2 = v.1.2 ∧ Int.natAbs (u.1.1 - v.1.1) = 2))

/-- Decidability of adjacency in `oneSidedTriangularLadder`. -/
instance instDecidableRelOneSidedTriangularLadderAdj :
    DecidableRel oneSidedTriangularLadder.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (triangularLadder.Adj u.1 v.1)

/-- Local finiteness of `oneSidedPathGraph`. -/
instance instFintypeOneSidedPathGraphNeighborSet (n : ℕ) :
    Fintype (oneSidedPathGraph.neighborSet n) :=
  Fintype.ofFinset (match n with | 0 => {1} | k + 1 => {k, k + 2}) fun m ↦ by
    cases n with
    | zero =>
      simp only [Finset.mem_singleton, SimpleGraph.mem_neighborSet, oneSidedPathGraph_adj]; omega
    | succ k =>
      simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborSet,
        oneSidedPathGraph_adj]; omega

/-- Local finiteness of `twoSidedPathGraph`. -/
instance instFintypeTwoSidedPathGraphNeighborSet (z : ℤ) :
    Fintype (twoSidedPathGraph.neighborSet z) :=
  Fintype.ofFinset {z - 1, z + 1} fun w ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborSet,
      twoSidedPathGraph_adj]; omega

/-- Local finiteness of `oneSidedSquareLadder`. -/
instance instFintypeOneSidedSquareLadderNeighborSet (v : Fin 2 × ℕ) :
    Fintype (oneSidedSquareLadder.neighborSet v) := SimpleGraph.boxProdFintypeNeighborSet v

/-- Local finiteness of `twoSidedSquareLadder`. -/
instance instFintypeTwoSidedSquareLadderNeighborSet (v : Fin 2 × ℤ) :
    Fintype (twoSidedSquareLadder.neighborSet v) := SimpleGraph.boxProdFintypeNeighborSet v

/-- The opposite row index in `Fin 2`. -/
def flipRow (r : Fin 2) : Fin 2 := 1 - r

theorem flipRow_def (r : Fin 2) : flipRow r = 1 - r := by rfl
@[simp] lemma flipRow_zero : flipRow 0 = 1 := by rfl
@[simp] lemma flipRow_one : flipRow 1 = 0 := by rfl
@[simp] lemma flipRow_flipRow (r : Fin 2) : flipRow (flipRow r) = r := by fin_cases r <;> rfl
lemma flipRow_ne (r : Fin 2) : flipRow r ≠ r := by fin_cases r <;> decide

lemma pathGraph_two_adj_iff {r s : Fin 2} :
    (SimpleGraph.pathGraph 2).Adj r s ↔ s = flipRow r := by
  fin_cases r <;> fin_cases s <;> simp [SimpleGraph.pathGraph_adj, flipRow]

@[simp] lemma oneSidedSquareLadder_adj {u v : Fin 2 × ℕ} :
    oneSidedSquareLadder.Adj u v ↔
      (v.1 = flipRow u.1 ∧ u.2 = v.2) ∨ ((u.2 + 1 = v.2 ∨ v.2 + 1 = u.2) ∧ u.1 = v.1) := by
  simp only [oneSidedSquareLadder, SimpleGraph.boxProd_adj, pathGraph_two_adj_iff,
    oneSidedPathGraph_adj]

@[simp] lemma twoSidedSquareLadder_adj {u v : Fin 2 × ℤ} :
    twoSidedSquareLadder.Adj u v ↔
      (v.1 = flipRow u.1 ∧ u.2 = v.2) ∨ (Int.natAbs (u.2 - v.2) = 1 ∧ u.1 = v.1) := by
  simp only [twoSidedSquareLadder, SimpleGraph.boxProd_adj, pathGraph_two_adj_iff,
    twoSidedPathGraph_adj]

lemma oneSidedSquareLadder_neighborFinset_zero (r : Fin 2) :
    oneSidedSquareLadder.neighborFinset (r, 0) = {(flipRow r, 0), (r, 1)} := by
  ext ⟨s, m⟩
  simp only [SimpleGraph.mem_neighborFinset, oneSidedSquareLadder_adj, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, by omega⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h1.symm⟩)⟩

lemma oneSidedSquareLadder_neighborFinset_succ (r : Fin 2) (k : ℕ) :
    oneSidedSquareLadder.neighborFinset (r, k + 1) =
      {(flipRow r, k + 1), (r, k), (r, k + 2)} := by
  ext ⟨s, m⟩
  simp only [SimpleGraph.mem_neighborFinset, oneSidedSquareLadder_adj, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h2.symm, by omega⟩)
    · exact Or.inr (Or.inl ⟨h2.symm, by omega⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr ⟨by omega, h1.symm⟩
    · exact Or.inr ⟨by omega, h1.symm⟩

lemma twoSidedSquareLadder_neighborFinset (r : Fin 2) (z : ℤ) :
    twoSidedSquareLadder.neighborFinset (r, z) =
      {(flipRow r, z), (r, z - 1), (r, z + 1)} := by
  ext ⟨s, w⟩
  simp only [SimpleGraph.mem_neighborFinset, twoSidedSquareLadder_adj, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · rcases show w = z - 1 ∨ w = z + 1 by omega with rfl | rfl
      · exact Or.inr (Or.inl ⟨h2.symm, rfl⟩)
      · exact Or.inr (Or.inr ⟨h2.symm, rfl⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr ⟨by omega, h1.symm⟩
    · exact Or.inr ⟨by omega, h1.symm⟩

/-- Diagonal neighbor in `triangularLadder` with `x`-coordinate decreased by `1`. -/
def triStepLeftDiag (u : TriVertex) : TriVertex :=
  ⟨(u.1.1 - 1, flipRow u.1.2), by
    rcases u with ⟨⟨x, r⟩, ⟨k, hk⟩⟩; dsimp at hk ⊢
    fin_cases r
    · exact ⟨k, by dsimp [flipRow] at hk ⊢; omega⟩
    · exact ⟨k - 1, by dsimp [flipRow] at hk ⊢; omega⟩⟩

/-- Diagonal neighbor in `triangularLadder` with `x`-coordinate increased by `1`. -/
def triStepRightDiag (u : TriVertex) : TriVertex :=
  ⟨(u.1.1 + 1, flipRow u.1.2), by
    rcases u with ⟨⟨x, r⟩, ⟨k, hk⟩⟩; dsimp at hk ⊢
    fin_cases r
    · exact ⟨k + 1, by dsimp [flipRow] at hk ⊢; omega⟩
    · exact ⟨k, by dsimp [flipRow] at hk ⊢; omega⟩⟩

/-- Horizontal neighbor in `triangularLadder` with `x`-coordinate decreased by `2`. -/
def triStepWest (u : TriVertex) : TriVertex :=
  ⟨(u.1.1 - 2, u.1.2), by rcases u with ⟨⟨x, r⟩, ⟨k, hk⟩⟩; exact ⟨k - 1, by dsimp at hk ⊢; omega⟩⟩

/-- Horizontal neighbor in `triangularLadder` with `x`-coordinate increased by `2`. -/
def triStepEast (u : TriVertex) : TriVertex :=
  ⟨(u.1.1 + 2, u.1.2), by rcases u with ⟨⟨x, r⟩, ⟨k, hk⟩⟩; exact ⟨k + 1, by dsimp at hk ⊢; omega⟩⟩

@[simp] lemma triStepLeftDiag_val (u : TriVertex) :
    (triStepLeftDiag u).1 = (u.1.1 - 1, flipRow u.1.2) := by rfl
@[simp] lemma triStepRightDiag_val (u : TriVertex) :
    (triStepRightDiag u).1 = (u.1.1 + 1, flipRow u.1.2) := by rfl
@[simp] lemma triStepWest_val (u : TriVertex) :
    (triStepWest u).1 = (u.1.1 - 2, u.1.2) := by rfl
@[simp] lemma triStepEast_val (u : TriVertex) :
    (triStepEast u).1 = (u.1.1 + 2, u.1.2) := by rfl

lemma mem_triNeighbors_iff {u v : TriVertex} :
    v ∈ ({triStepLeftDiag u, triStepRightDiag u, triStepWest u, triStepEast u} :
      Finset TriVertex) ↔ triangularLadder.Adj u v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, triangularLadder_adj, Subtype.ext_iff,
    Prod.ext_iff, triStepLeftDiag, triStepRightDiag, triStepWest, triStepEast]
  rcases u with ⟨⟨ux, ur⟩, _⟩; rcases v with ⟨⟨vx, vr⟩, _⟩; dsimp
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, (h2 ▸ flipRow_ne ur).symm⟩
    · exact Or.inl ⟨by omega, (h2 ▸ flipRow_ne ur).symm⟩
    · exact Or.inr ⟨h2.symm, by omega⟩
    · exact Or.inr ⟨h2.symm, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hvr : vr = flipRow ur := by fin_cases ur <;> fin_cases vr <;> simp_all [flipRow]
      rcases show vx = ux - 1 ∨ vx = ux + 1 by omega with rfl | rfl
      · exact Or.inl ⟨rfl, hvr⟩
      · exact Or.inr (Or.inl ⟨rfl, hvr⟩)
    · rcases show vx = ux - 2 ∨ vx = ux + 2 by omega with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1.symm⟩))

/-- Local finiteness of `triangularLadder`. -/
instance instFintypeTriangularLadderNeighborSet (u : TriVertex) :
    Fintype (triangularLadder.neighborSet u) :=
  Fintype.ofFinset {triStepLeftDiag u, triStepRightDiag u, triStepWest u, triStepEast u}
    fun _ ↦ mem_triNeighbors_iff

lemma triangularLadder_neighborFinset (u : TriVertex) :
    triangularLadder.neighborFinset u =
      {triStepLeftDiag u, triStepRightDiag u, triStepWest u, triStepEast u} := by
  ext v; simp only [SimpleGraph.mem_neighborFinset]; exact mem_triNeighbors_iff.symm

/-- Local finiteness of `oneSidedTriangularLadder`. -/
instance instFintypeOneSidedTriangularLadderNeighborSet (u : OneSidedTriVertex) :
    Fintype (oneSidedTriangularLadder.neighborSet u) :=
  Fintype.ofFinset ((triangularLadder.neighborFinset u.1).subtype (fun v : TriVertex ↦ 0 ≤ v.1.1))
    fun v ↦ by simp [SimpleGraph.mem_neighborSet]

lemma oneSidedTriangularLadder_neighborFinset_narrowCorner :
    oneSidedTriangularLadder.neighborFinset narrowCorner =
      {wideCorner, ⟨triStepEast narrowCorner.1, by decide⟩} := by
  ext ⟨v, hv⟩
  rw [SimpleGraph.mem_neighborFinset, oneSidedTriangularLadder_adj,
    ← SimpleGraph.mem_neighborFinset, triangularLadder_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  have h1 : v.1 ≠ (triStepLeftDiag narrowCorner.1).1 := fun h ↦ by
    have hv' : 0 ≤ v.1.1 := hv; rw [h] at hv'; exact absurd hv' (by decide)
  have h2 : v.1 ≠ (triStepWest narrowCorner.1).1 := fun h ↦ by
    have hv' : 0 ≤ v.1.1 := hv; rw [h] at hv'; exact absurd hv' (by decide)
  have hr : (triStepRightDiag narrowCorner.1).1 = wideCorner.1.1 := by decide
  rw [hr]; tauto

lemma oneSidedTriangularLadder_neighborFinset_wideCorner :
    oneSidedTriangularLadder.neighborFinset wideCorner =
      {narrowCorner, ⟨triStepRightDiag wideCorner.1, by decide⟩,
        ⟨triStepEast wideCorner.1, by decide⟩} := by
  ext ⟨v, hv⟩
  rw [SimpleGraph.mem_neighborFinset, oneSidedTriangularLadder_adj,
    ← SimpleGraph.mem_neighborFinset, triangularLadder_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  have h1 : v.1 ≠ (triStepWest wideCorner.1).1 := fun h ↦ by
    have hv' : 0 ≤ v.1.1 := hv; rw [h] at hv'; exact absurd hv' (by decide)
  have hl : (triStepLeftDiag wideCorner.1).1 = narrowCorner.1.1 := by decide
  rw [hl]; tauto

lemma oneSidedTriangularLadder_neighborFinset_of_two_le (u : OneSidedTriVertex)
    (hu : 2 ≤ u.1.1.1) :
    oneSidedTriangularLadder.neighborFinset u =
      {⟨triStepLeftDiag u.1, by dsimp [triStepLeftDiag]; omega⟩,
       ⟨triStepRightDiag u.1, by dsimp [triStepRightDiag]; omega⟩,
       ⟨triStepWest u.1, by dsimp [triStepWest]; omega⟩,
       ⟨triStepEast u.1, by dsimp [triStepEast]; omega⟩} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, oneSidedTriangularLadder_adj,
    ← SimpleGraph.mem_neighborFinset, triangularLadder_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]

/-! ### 3. Walk Width -/

section WalkWidth

variable {V : Type*} (G : SimpleGraph V)

/-- Minimum value of an integer coordinate `xCoord` along the vertices of a walk. -/
def walkMinX (xCoord : V → ℤ) : ∀ {u v : V}, G.Walk u v → ℤ
  | u, _, .nil => xCoord u
  | u, _, .cons _ q => min (xCoord u) (walkMinX xCoord q)

/-- Maximum value of an integer coordinate `xCoord` along the vertices of a walk. -/
def walkMaxX (xCoord : V → ℤ) : ∀ {u v : V}, G.Walk u v → ℤ
  | u, _, .nil => xCoord u
  | u, _, .cons _ q => max (xCoord u) (walkMaxX xCoord q)

/-- Horizontal width (span of `xCoord`) of a walk. -/
def walkWidth (xCoord : V → ℤ) {u v : V} (p : G.Walk u v) : ℕ :=
  (walkMaxX G xCoord p - walkMinX G xCoord p).toNat

theorem walkWidth_eq (xCoord : V → ℤ) {u v : V} (p : G.Walk u v) :
    walkWidth G xCoord p = (walkMaxX G xCoord p - walkMinX G xCoord p).toNat := by rfl

@[simp] lemma walkMinX_nil (xCoord : V → ℤ) (u : V) :
    walkMinX G xCoord (.nil : G.Walk u u) = xCoord u := by rfl
@[simp] lemma walkMinX_cons (xCoord : V → ℤ) {u w v : V} (h : G.Adj u w) (q : G.Walk w v) :
    walkMinX G xCoord (.cons h q) = min (xCoord u) (walkMinX G xCoord q) := by rfl
@[simp] lemma walkMaxX_nil (xCoord : V → ℤ) (u : V) :
    walkMaxX G xCoord (.nil : G.Walk u u) = xCoord u := by rfl
@[simp] lemma walkMaxX_cons (xCoord : V → ℤ) {u w v : V} (h : G.Adj u w) (q : G.Walk w v) :
    walkMaxX G xCoord (.cons h q) = max (xCoord u) (walkMaxX G xCoord q) := by rfl
@[simp] lemma walkWidth_nil (xCoord : V → ℤ) (u : V) :
    walkWidth G xCoord (.nil : G.Walk u u) = 0 := by simp [walkWidth]

lemma walkMinX_le_of_mem_support (xCoord : V → ℤ) {u v : V} (p : G.Walk u v)
    {z : V} (hz : z ∈ p.support) : walkMinX G xCoord p ≤ xCoord z := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ le_rfl
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ min_le_left _ _) fun h ↦ le_trans (min_le_right _ _) (ih h)

lemma le_walkMaxX_of_mem_support (xCoord : V → ℤ) {u v : V} (p : G.Walk u v)
    {z : V} (hz : z ∈ p.support) : xCoord z ≤ walkMaxX G xCoord p := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ le_rfl
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ le_max_left _ _) fun h ↦ le_trans (ih h) (le_max_right _ _)

lemma walkMinX_le_walkMaxX (xCoord : V → ℤ) {u v : V} (p : G.Walk u v) :
    walkMinX G xCoord p ≤ walkMaxX G xCoord p :=
  le_trans (walkMinX_le_of_mem_support G xCoord p p.start_mem_support)
    (le_walkMaxX_of_mem_support G xCoord p p.start_mem_support)

lemma walkMinX_append (xCoord : V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkMinX G xCoord (p.append q) = min (walkMinX G xCoord p) (walkMinX G xCoord q) := by
  induction p with
  | nil =>
    exact (min_eq_right (walkMinX_le_of_mem_support G xCoord q q.start_mem_support)).symm
  | cons _ _ ih => simp only [SimpleGraph.Walk.cons_append, walkMinX_cons, ih, min_assoc]

lemma walkMaxX_append (xCoord : V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkMaxX G xCoord (p.append q) = max (walkMaxX G xCoord p) (walkMaxX G xCoord q) := by
  induction p with
  | nil =>
    exact (max_eq_right (le_walkMaxX_of_mem_support G xCoord q q.start_mem_support)).symm
  | cons _ _ ih => simp only [SimpleGraph.Walk.cons_append, walkMaxX_cons, ih, max_assoc]

lemma walkWidth_le_length {xCoord : V → ℤ}
    (hLip : ∀ a b, G.Adj a b → Int.natAbs (xCoord a - xCoord b) ≤ 1)
    {u v : V} (p : G.Walk u v) : walkWidth G xCoord p ≤ p.length := by
  suffices h : walkMaxX G xCoord p - walkMinX G xCoord p ≤ p.length by unfold walkWidth; omega
  induction p with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    have := hLip a b h
    have := walkMinX_le_of_mem_support G xCoord q q.start_mem_support
    have := le_walkMaxX_of_mem_support G xCoord q q.start_mem_support
    simp only [walkMaxX_cons, walkMinX_cons, SimpleGraph.Walk.length_cons, Nat.cast_add,
      Nat.cast_one]; omega

lemma walkWidth_append_of_le (xCoord : V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : walkMaxX G xCoord p ≤ xCoord v) (hq : xCoord v ≤ walkMinX G xCoord q) :
    walkWidth G xCoord (p.append q) = walkWidth G xCoord p + walkWidth G xCoord q := by
  have := le_walkMaxX_of_mem_support G xCoord p p.end_mem_support
  have := walkMinX_le_of_mem_support G xCoord q q.start_mem_support
  have := walkMinX_le_walkMaxX G xCoord p; have := walkMinX_le_walkMaxX G xCoord q
  simp only [walkWidth, walkMinX_append, walkMaxX_append]; omega

lemma walkWidth_append_of_ge (xCoord : V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : xCoord v ≤ walkMinX G xCoord p) (hq : walkMaxX G xCoord q ≤ xCoord v) :
    walkWidth G xCoord (p.append q) = walkWidth G xCoord p + walkWidth G xCoord q := by
  have := walkMinX_le_of_mem_support G xCoord p p.end_mem_support
  have := le_walkMaxX_of_mem_support G xCoord q q.start_mem_support
  have := walkMinX_le_walkMaxX G xCoord p; have := walkMinX_le_walkMaxX G xCoord q
  simp only [walkWidth, walkMinX_append, walkMaxX_append]; omega

lemma walkWidth_map_isometry {W : Type*} {H : SimpleGraph W}
    (f : G →g H) (xCoord : V → ℤ) (xCoord' : W → ℤ) (s c : ℤ)
    (hs : s = 1 ∨ s = -1) (hIso : ∀ v, xCoord' (f v) = s * xCoord v + c)
    {u v : V} (p : G.Walk u v) :
    walkWidth H xCoord' (p.map f) = walkWidth G xCoord p := by
  have hPair : ∀ {a b : V} (q : G.Walk a b),
      (s = 1 → walkMinX H xCoord' (q.map f) = walkMinX G xCoord q + c ∧
        walkMaxX H xCoord' (q.map f) = walkMaxX G xCoord q + c) ∧
      (s = -1 → walkMinX H xCoord' (q.map f) = -walkMaxX G xCoord q + c ∧
        walkMaxX H xCoord' (q.map f) = -walkMinX G xCoord q + c) := by
    intro a b q; induction q with
    | nil => constructor <;> (rintro rfl; simp [hIso])
    | cons _ _ ih =>
      constructor
      · rintro rfl; obtain ⟨h1, h2⟩ := ih.1 rfl
        simp only [SimpleGraph.Walk.map_cons, walkMinX_cons, walkMaxX_cons, hIso, one_mul, h1, h2]
        omega
      · rintro rfl; obtain ⟨h1, h2⟩ := ih.2 rfl
        simp only [SimpleGraph.Walk.map_cons, walkMinX_cons, walkMaxX_cons, hIso, neg_mul, one_mul,
          h1, h2]; omega
  rcases hs with rfl | rfl
  · obtain ⟨h1, h2⟩ := (hPair p).1 rfl; simp only [walkWidth, h1, h2]; omega
  · obtain ⟨h1, h2⟩ := (hPair p).2 rfl; simp only [walkWidth, h1, h2]; omega

end WalkWidth

end Papers.arxiv_2207_00539
