module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.RecursiveAlgorithm

/-!
# Total Unoriented Path Count

Formalization of the total unoriented simple path count identity from Section 6 of Ivan Jokić
and Piet Van Mieghem, *Number of paths in a graph* (`arXiv:2209.08840v1`).

## Main declarations

- **Oriented and unoriented positive-length simple paths**:
  `Papers.arxiv_2209_08840.PosPath`,
  `Papers.arxiv_2209_08840.instDecidableEqPosPath`,
  `Papers.arxiv_2209_08840.instFintypePosPath`,
  `Papers.arxiv_2209_08840.PosPath.reverse`,
  `Papers.arxiv_2209_08840.PosPath.reverse_def`,
  `Papers.arxiv_2209_08840.PosPath.reverse_reverse`,
  `Papers.arxiv_2209_08840.PosPath.start_ne_end`,
  `Papers.arxiv_2209_08840.PosPath.reverse_ne`,
  `Papers.arxiv_2209_08840.posPathSetoid`,
  `Papers.arxiv_2209_08840.instDecidableRelPosPathSetoid`,
  `Papers.arxiv_2209_08840.UnorientedPosPath`.
- **Total path count identities**:
  `Papers.arxiv_2209_08840.two_mul_card_unorientedPosPath_eq_card_posPath`,
  `Papers.arxiv_2209_08840.card_posPath_eq_sum_pathMatrix`,
  `Papers.arxiv_2209_08840.two_mul_card_unorientedPosPath_eq_sum_pathMatrix`,
  `Papers.arxiv_2209_08840.card_unorientedPosPath_eq_half_sum_pathMatrix`,
  `Papers.arxiv_2209_08840.two_mul_card_unorientedPosPath_eq_sum_determinePaths`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Section 6, total unoriented path
count $\frac{1}{2} \sum_{i=1}^{N-1} u^T P_i u$.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Oriented and Unoriented Positive-Length Simple Paths -/

section OrientedAndUnorientedPaths

/-- Directed (oriented) simple paths of positive length in `G`. -/
@[ext]
structure PosPath {V : Type*} (G : SimpleGraph V) where
  /-- Starting vertex of the path. -/
  start : V
  /-- Ending vertex of the path. -/
  finish : V
  /-- Underlying walk from `start` to `finish`. -/
  walk : G.Walk start finish
  /-- Proof that `walk` visits no repeated vertices. -/
  isPath : walk.IsPath
  /-- Proof that `walk` has length at least `1`. -/
  length_pos : 1 ≤ walk.length

/-- Equivalence between positive-length simple paths in `G` and dependent path triples of
length at least `1`. -/
def posPathEquivSigma {V : Type*} (G : SimpleGraph V) :
    PosPath G ≃ {p : Σ u v : V, G.Path u v // 1 ≤ p.2.2.val.length} where
  toFun p := ⟨⟨p.start, p.finish, ⟨p.walk, p.isPath⟩⟩, p.length_pos⟩
  invFun p :=
    { start := p.1.1
      finish := p.1.2.1
      walk := p.1.2.2.val
      isPath := p.1.2.2.property
      length_pos := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `PosPath G` when vertex equality is decidable. -/
instance instDecidableEqPosPath {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    DecidableEq (PosPath G) :=
  Equiv.decidableEq (posPathEquivSigma G)

/-- Fintype instance on `PosPath G` for finite simple graphs. -/
instance instFintypePosPath {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Fintype (PosPath G) :=
  Fintype.ofEquiv _ (posPathEquivSigma G).symm

/-- Reverses a positive-length simple path, swapping its start and end vertices. -/
@[expose] def PosPath.reverse {V : Type*} {G : SimpleGraph V} (p : PosPath G) : PosPath G where
  start := p.finish
  finish := p.start
  walk := p.walk.reverse
  isPath := p.isPath.reverse
  length_pos := by simpa using p.length_pos

/-- Definitional unfolding of `PosPath.reverse`. -/
theorem PosPath.reverse_def {V : Type*} {G : SimpleGraph V} (p : PosPath G) :
    p.reverse =
      { start := p.finish
        finish := p.start
        walk := p.walk.reverse
        isPath := p.isPath.reverse
        length_pos := by simpa using p.length_pos } := rfl

/-- Reversal of positive-length simple paths is an involution. -/
@[simp, grind =]
theorem PosPath.reverse_reverse {V : Type*} {G : SimpleGraph V} (p : PosPath G) :
    p.reverse.reverse = p := by
  rcases p with ⟨u, v, w, hp, hl⟩
  simp [PosPath.reverse_def, Walk.reverse_reverse]

/-- A positive-length simple path has distinct endpoints. -/
theorem PosPath.start_ne_end {V : Type*} {G : SimpleGraph V} (p : PosPath G) :
    p.start ≠ p.finish := by
  rcases p with ⟨u, v, w, hp, hl⟩
  intro huv
  dsimp only at huv hl
  subst huv
  have hnil : w.Nil := Walk.isPath_iff_nil.mp hp
  have hlen0 : w.length = 0 := Walk.Nil.length_eq_zero hnil
  omega

/-- Reversal on `PosPath` is fixed-point-free. -/
theorem PosPath.reverse_ne {V : Type*} {G : SimpleGraph V} (p : PosPath G) :
    p.reverse ≠ p := by
  intro h
  have hstart := congrArg PosPath.start h
  exact p.start_ne_end hstart.symm

/-- Equivalence relation on positive-length simple paths identifying each path with its
reversal. -/
def posPathSetoid {V : Type*} (G : SimpleGraph V) : Setoid (PosPath G) where
  r p q := p = q ∨ p = q.reverse
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (PosPath.reverse_reverse _).symm
      trans := by
        rintro p q r (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (PosPath.reverse_reverse _) }

/-- Decidability of the reversal equivalence relation on `PosPath G`. -/
instance instDecidableRelPosPathSetoid {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    DecidableRel (posPathSetoid G).r :=
  fun p q ↦ inferInstanceAs (Decidable (p = q ∨ p = q.reverse))

/-- Unoriented simple paths of positive length in `G`, defined as the quotient of
`PosPath G` by the reversal involution. -/
abbrev UnorientedPosPath {V : Type*} (G : SimpleGraph V) :=
  Quotient (posPathSetoid G)

end OrientedAndUnorientedPaths

/-! ### 2. Total Unoriented Path Count Identities -/

section TotalPathCount

/-- Because reversal is a fixed-point-free involution on `PosPath G`, twice the number
of unoriented positive-length paths equals the number of directed positive-length paths. -/
theorem two_mul_card_unorientedPosPath_eq_card_posPath {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    2 * Fintype.card (UnorientedPosPath G) = Fintype.card (PosPath G) := by
  have hsigma :
      Fintype.card (PosPath G) =
        ∑ q : UnorientedPosPath G,
          Fintype.card {p : PosPath G // Quotient.mk (posPathSetoid G) p = q} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (posPathSetoid G))).symm
  have hfiber :
      ∀ q : UnorientedPosPath G,
        Fintype.card {p : PosPath G // Quotient.mk (posPathSetoid G) p = q} = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h p₀ =>
      have e :
          {p : PosPath G // Quotient.mk (posPathSetoid G) p = Quotient.mk (posPathSetoid G) p₀} ≃
            Bool :=
        { toFun := fun p ↦ decide (p.1 = p₀)
          invFun := fun b ↦
            if b then ⟨p₀, rfl⟩ else ⟨p₀.reverse, Quotient.sound (Or.inr rfl)⟩
          left_inv := by
            rintro ⟨p, hp⟩
            have hrel : p = p₀ ∨ p = p₀.reverse := Quotient.exact hp
            rcases hrel with rfl | rfl
            · simp
            · simp [PosPath.reverse_ne p₀]
          right_inv := by
            intro b
            cases b <;> simp [PosPath.reverse_ne p₀] }
      rw [Fintype.card_congr e, Fintype.card_bool]
  rw [hsigma]
  simp [hfiber, mul_comm]

private lemma allOnesVec_dotProduct_mulVec_allOnesVec {V R : Type*} [Fintype V]
    [NonAssocSemiring R] (M : Matrix V V R) :
    allOnesVec V R ⬝ᵥ (M *ᵥ allOnesVec V R) = ∑ u : V, ∑ v : V, M u v := by
  simp [dotProduct, Matrix.mulVec, allOnesVec_apply]

/-- The number of directed positive-length simple paths in `G` equals the sum over
`1 ≤ k < Fintype.card V` of the entry sums `uᵀ * P_k * u`. -/
theorem card_posPath_eq_sum_pathMatrix {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card (PosPath G) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V),
        allOnesVec V ℕ ⬝ᵥ (pathMatrix G ℕ k *ᵥ allOnesVec V ℕ) := by
  let e :
      PosPath G ≃
        Σ k : Finset.Ico 1 (Fintype.card V),
          Σ u v : V, {w : G.Walk u v // w ∈ pathFinset G k.1 u v} :=
    { toFun := fun p ↦
        ⟨⟨p.walk.length, Finset.mem_Ico.mpr ⟨p.length_pos, p.isPath.length_lt⟩⟩,
          p.start, p.finish, ⟨p.walk, (mem_pathFinset_iff G).mpr ⟨p.isPath, rfl⟩⟩⟩
      invFun := fun ⟨⟨k, hk⟩, u, v, ⟨w, hw⟩⟩ ↦
        { start := u
          finish := v
          walk := w
          isPath := ((mem_pathFinset_iff G).mp hw).1
          length_pos := by
            rw [((mem_pathFinset_iff G).mp hw).2]
            exact (Finset.mem_Ico.mp hk).1 }
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, ⟨_, hw⟩⟩ ↦ by
        have hlen := ((mem_pathFinset_iff G).mp hw).2
        subst hlen
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sigma, Fintype.card_coe]
  rw [Finset.sum_coe_sort (Finset.Ico 1 (Fintype.card V))
    fun k ↦ ∑ u : V, ∑ v : V, (pathFinset G k u v).card]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [allOnesVec_dotProduct_mulVec_allOnesVec]
  simp [pathMatrix_apply]

/-- Twice the total number of unoriented positive-length simple paths in `G` equals
`∑ k ∈ Finset.Ico 1 (Fintype.card V), allOnesVec V ℕ ⬝ᵥ (pathMatrix G ℕ k *ᵥ allOnesVec V ℕ)`. -/
theorem two_mul_card_unorientedPosPath_eq_sum_pathMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    2 * Fintype.card (UnorientedPosPath G) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V),
        allOnesVec V ℕ ⬝ᵥ (pathMatrix G ℕ k *ᵥ allOnesVec V ℕ) :=
  (two_mul_card_unorientedPosPath_eq_card_posPath G).trans
    (card_posPath_eq_sum_pathMatrix G)

/-- Over any field `R` of characteristic zero, the total number of unoriented positive-length
simple paths in `G` equals `2⁻¹ * ∑ k ∈ Finset.Ico 1 (Fintype.card V), uᵀ * P_k * u`. -/
theorem card_unorientedPosPath_eq_half_sum_pathMatrix {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Field R] [CharZero R] :
    (Fintype.card (UnorientedPosPath G) : R) =
      (2 : R)⁻¹ *
        ∑ k ∈ Finset.Ico 1 (Fintype.card V),
          allOnesVec V R ⬝ᵥ (pathMatrix G R k *ᵥ allOnesVec V R) := by
  have hnat :=
    congrArg (Nat.cast (R := R)) (two_mul_card_unorientedPosPath_eq_sum_pathMatrix G)
  push_cast at hnat
  have hsum :
      (∑ k ∈ Finset.Ico 1 (Fintype.card V),
        ((allOnesVec V ℕ ⬝ᵥ (pathMatrix G ℕ k *ᵥ allOnesVec V ℕ) : ℕ) : R)) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V),
        allOnesVec V R ⬝ᵥ (pathMatrix G R k *ᵥ allOnesVec V R) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [allOnesVec_dotProduct_mulVec_allOnesVec, pathMatrix_apply]
  rw [hsum] at hnat
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  rw [← hnat, inv_mul_cancel_left₀ h2]

/-- Total unoriented path count expressed directly in terms of `determinePaths`. -/
theorem two_mul_card_unorientedPosPath_eq_sum_determinePaths {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {order : List V}
    (horder : order.Nodup ∧ ∀ v : V, v ∈ order) :
    2 * Fintype.card (UnorientedPosPath G) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V),
        allOnesVec V ℕ ⬝ᵥ (determinePaths G order k *ᵥ allOnesVec V ℕ) := by
  rw [two_mul_card_unorientedPosPath_eq_sum_pathMatrix G]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem := Finset.mem_Ico.mp hk
  rw [determinePaths_eq_pathMatrix G horder hmem.1 hmem.2]

end TotalPathCount

end Papers.arxiv_2209_08840
