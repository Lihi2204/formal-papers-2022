module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.Multigraph
public import TauCeti.Combinatorics.Young.Addable

/-!
# The Order $<_{r,s,c}$, Addable Corners, Successors, and Triangular Diagrams $\lambda_{r,s,k}$

Formalizes §4.2 (excluding Corollaries 4.5–4.6, which belong to `SuccessorDifferences`) of Eve
Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): the strict point
order $<_{r,s,c}$, addable corners, minimal-weight $<'_{r,s,c}$-successors, the transitive partition
order $<_{r,s,c}$, accumulation points, and the triangular diagrams $\lambda_{r,s,k}$ (Propositions
4.7 and 4.9).

## Main declarations

- `rscPointLt`, `IsAddableCorner`, `addCorner`, `addableCorners`, `minAddableWeight`: the point
  order $<_{r,s,c}$, addable corners in paper coordinates `(x, y)`, and minimal addable weight.
- `IsRscSucc`, `exists_isRscSucc`, `RscLt`, `RscLe`, `IsRscAccumulationPoint`: minimal-weight
  successors $<'_{r,s,c}$, transitive closure $<_{r,s,c}$, reflexive-transitive closure
  $\le_{r,s,c}$, and accumulation points.
- `rskDiagram`, `le_rskDiagram_of_lt_of_isRscSucc`, `isRscAccumulationPoint_rskDiagram`,
  `rskDiagram_eq_of_isRscSucc_chain`, `lt_rskDiagram_iff_rscLt`, `le_rskDiagram_iff_rscLe`:
  the diagrams $\lambda_{r,s,k}$, closure under $<'_{r,s,c}$-successors, accumulation property, and
  eventual hitting along successor chains.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §4.2)

- Unlabelled Defs & Ex `rscexamples` (1426–1462): `rscPointLt`, `IsAddableCorner`, `addCorner`,
  `addableCorners`, `minAddableWeight`, `IsRscSucc`, `exists_isRscSucc`, `RscLt`, `RscLe`,
  `isRscSucc_three_two_two_three_one_iff`, `isRscSucc_three_two_two_three_two_iff`,
  `lt_and_not_rscLt_three_two_two_three_one_four_one`, `IsRscAccumulationPoint`.
- Def `def:lambdarsk` (1468), Prop `accumulation point` (1493), Ex (1505), & Prop
  `rskeventualsuccessor` (1508): `rskDiagram`, `le_rskDiagram_of_lt_of_isRscSucc`,
  `isRscAccumulationPoint_rskDiagram`, `isRscAccumulationPoint_one_one_two_colTwo`,
  `forall_ne_rskDiagram_one_one_colTwo`, `rskDiagram_eq_of_isRscSucc_chain`,
  `lt_rskDiagram_iff_rscLt`, `le_rskDiagram_iff_rscLe`.

## Formalization notes
None.
-/

@[expose] public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 3. The order $<_{r,s,c}$, addable corners, successors, and accumulation points -/

/-- Strict partial order $(x_1, y_1) <_{r,s,c} (x_2, y_2)$ on lattice points in $\mathbb{N}^2$. -/
def rscPointLt (r s c : ℕ) (p₁ p₂ : ℕ × ℕ) : Prop :=
  s * p₁.1 + r * p₁.2 < s * p₂.1 + r * p₂.2 ∨
    (s * p₁.1 + r * p₁.2 = s * p₂.1 + r * p₂.2 ∧
      (((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ZMod c) = (((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ZMod c) ∧
      (p₁.1 : ℤ) - (p₁.2 : ℤ) < (p₂.1 : ℤ) - (p₂.2 : ℤ))
theorem rscPointLt_def (r s c : ℕ) (p₁ p₂ : ℕ × ℕ) :
    rscPointLt r s c p₁ p₂ ↔
      s * p₁.1 + r * p₁.2 < s * p₂.1 + r * p₂.2 ∨
        (s * p₁.1 + r * p₁.2 = s * p₂.1 + r * p₂.2 ∧
          (((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ZMod c) = (((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ZMod c) ∧
          (p₁.1 : ℤ) - (p₁.2 : ℤ) < (p₂.1 : ℤ) - (p₂.2 : ℤ)) := Iff.rfl

theorem rscPointLt_iff_mrscVertexMap {r s c : ℕ} {p₁ p₂ : ℕ × ℕ} :
    rscPointLt r s c p₁ p₂ ↔
      (mrscVertexMap r s c p₁).1 < (mrscVertexMap r s c p₂).1 ∨
        (mrscVertexMap r s c p₁ = mrscVertexMap r s c p₂ ∧
          (p₁.1 : ℤ) - (p₁.2 : ℤ) < (p₂.1 : ℤ) - (p₂.2 : ℤ)) := by
  rw [rscPointLt_def, ← mrscEquiv_iff_mrscVertexMap_eq, mrscEquiv_def, and_assoc]
  exact or_congr_left (by simp only [mrscVertexMap_apply]; norm_cast)

theorem rscPointLt_irrefl (r s c : ℕ) (p : ℕ × ℕ) : ¬ rscPointLt r s c p p := by
  rintro (h | ⟨_, _, h⟩) <;> exact lt_irrefl _ h
theorem rscPointLt.trans {r s c : ℕ} {p₁ p₂ p₃ : ℕ × ℕ}
    (h₁₂ : rscPointLt r s c p₁ p₂) (h₂₃ : rscPointLt r s c p₂ p₃) : rscPointLt r s c p₁ p₃ := by
  rcases h₁₂ with h1 | ⟨he1, hm1, hd1⟩ <;> rcases h₂₃ with h2 | ⟨he2, hm2, hd2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, hm1.trans hm2, hd1.trans hd2⟩
theorem rscPointLt.asymm {r s c : ℕ} {p₁ p₂ : ℕ × ℕ} (h : rscPointLt r s c p₁ p₂) :
    ¬ rscPointLt r s c p₂ p₁ := fun h' ↦ rscPointLt_irrefl r s c p₁ (h.trans h')
/-- `rscPointLt r s c` is a strict partial order on `ℕ × ℕ`. -/
instance instIsStrictOrderRscPointLt (r s c : ℕ) : IsStrictOrder (ℕ × ℕ) (rscPointLt r s c) where
  irrefl := rscPointLt_irrefl r s c
  trans _ _ _ := rscPointLt.trans
/-- Predicate for `p = (x, y) : ℕ × ℕ` to be the bottom-left corner of a box `(y, x)` addable to
`lam`. -/
def IsAddableCorner (lam : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  p.1 = lam.rowLen p.2 ∧ (p.2 = 0 ∨ p.1 < lam.rowLen (p.2 - 1))
theorem isAddableCorner_def (lam : YoungDiagram) (p : ℕ × ℕ) :
    IsAddableCorner lam p ↔ p.1 = lam.rowLen p.2 ∧ (p.2 = 0 ∨ p.1 < lam.rowLen (p.2 - 1)) := Iff.rfl
/-- `IsAddableCorner` is decidable on every lattice point. -/
instance instDecidableIsAddableCorner (lam : YoungDiagram) (p : ℕ × ℕ) :
    Decidable (IsAddableCorner lam p) := inferInstanceAs (Decidable (_ ∧ _))
/-- `p = (x, y)` is an addable corner of `lam` iff the swapped Mathlib cell `p.swap = (y, x)`
satisfies `lam.IsAddable`. -/
@[simp, grind =] theorem isAddableCorner_iff_isAddable_swap {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsAddableCorner lam p ↔ lam.IsAddable p.swap := by
  obtain ⟨x, y⟩ := p; rw [isAddableCorner_def, Prod.swap_prod_mk, isAddable_iff_rowLen]
  refine and_congr_right fun _ ↦ ?_; rcases y with _ | y' <;> simp
/-- `(x, y)` is an addable corner of `lam` iff `(y, x) ∉ lam` and `insert (y, x) lam.cells` is a
lower set (valid Young diagram). -/
theorem isAddableCorner_iff_isLowerSet {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsAddableCorner lam p ↔
      (p.2, p.1) ∉ lam ∧ IsLowerSet (insert (p.2, p.1) (lam.cells : Set (ℕ × ℕ))) := by
  rw [isAddableCorner_iff_isAddable_swap, isAddable_iff_isLowerSet, Prod.swap]
theorem isAddableCorner_iff_exists_cells_eq_insert {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsAddableCorner lam p ↔
      (p.2, p.1) ∉ lam ∧ ∃ μ : YoungDiagram, μ.cells = insert (p.2, p.1) lam.cells := by
  rw [isAddableCorner_iff_isLowerSet]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨⟨insert (p.2, p.1) lam.cells, by simpa using h⟩, rfl⟩,
      fun ⟨μ, hμ⟩ ↦ by simpa [hμ] using μ.isLowerSet⟩
/-- `(x, y)` is an addable corner of `lam` iff the boundary of `lam` has south step
`(x, y + 1) → (x, y)` followed by east step `(x, y) → (x + 1, y)`. -/
theorem isAddableCorner_iff_isBoundarySouthStep_and_eastStep {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsAddableCorner lam p ↔ IsBoundarySouthStep lam p.1 p.2 ∧ IsBoundaryEastStep lam p.1 p.2 := by
  obtain ⟨x, y⟩ := p; rw [isAddableCorner_def, isBoundarySouthStep_iff, isBoundaryEastStep_def]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, ?_⟩⟩
  · rcases y with _ | y'
    · exact Or.inl ⟨rfl, hx.symm.le⟩
    · exact Or.inr ⟨Nat.succ_pos _, hx.symm.le, hy.resolve_left (Nat.succ_ne_zero _)⟩
  · rcases hy with ⟨rfl, _⟩ | ⟨_, _, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr hlt
theorem IsAddableCorner.isBoundaryVert {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) : IsBoundaryVert lam p :=
  Or.inl ⟨.east p.1 p.2 (isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp).2, rfl⟩
theorem IsAddableCorner.boundarySeq_eq {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    boundarySeq lam ((p.1 : ℤ) - (p.2 : ℤ)) = .south ∧
      boundarySeq lam ((p.1 : ℤ) - (p.2 : ℤ) + 1) = .east := by
  obtain ⟨hS, hE⟩ := isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp
  have hs_idx : boundaryEdgeIndex (.south p.1 p.2 hS) = (p.1 : ℤ) - (p.2 : ℤ) := rfl
  have he_idx : boundaryEdgeIndex (.east p.1 p.2 hE) = (p.1 : ℤ) - (p.2 : ℤ) + 1 := by
    rw [boundaryEdgeIndex_east]; ring
  exact ⟨by rw [boundarySeq_apply, ← hs_idx, boundaryTour_boundaryEdgeIndex]; rfl,
    by rw [boundarySeq_apply, ← he_idx, boundaryTour_boundaryEdgeIndex]; rfl⟩
theorem exists_isAddableCorner_of_boundarySeq_south_east {lam : YoungDiagram} {i : ℤ}
    (hS : boundarySeq lam i = .south) (hE : boundarySeq lam (i + 1) = .east) :
    ∃ p : ℕ × ℕ, IsAddableCorner lam p ∧ (p.1 : ℤ) - (p.2 : ℤ) = i := by
  have hcirc := congrArg Subtype.val ((isCompleteCircuit_boundaryTour lam).2 i)
  simp only [boundaryGraph_tgt_coe, boundaryGraph_src_coe] at hcirc
  have hdS : (boundaryTour lam i).dir = .south := hS
  have hdE : (boundaryTour lam (i + 1)).dir = .east := hE
  have hi_idx : boundaryEdgeIndex (boundaryTour lam i) = i := boundaryEdgeIndex_boundaryTour lam i
  cases he1 : boundaryTour lam i with
  | east _ _ _ => rw [he1] at hdS; cases hdS
  | south x y hs =>
    cases he2 : boundaryTour lam (i + 1) with
    | south _ _ _ => rw [he2] at hdE; cases hdE
    | east x' y' he =>
      rw [he1, he2, BoundaryEdge.tgtPt_south, BoundaryEdge.srcPt_east] at hcirc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcirc; rw [he1, boundaryEdgeIndex_south] at hi_idx
      exact ⟨(x, y), isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mpr ⟨hs, he⟩, hi_idx⟩
/-- Distinct addable corners of `lam` have distinct diagonal indices `x - y`. -/
theorem IsAddableCorner.sub_injective {lam : YoungDiagram} {p q : ℕ × ℕ}
    (hp : IsAddableCorner lam p) (hq : IsAddableCorner lam q)
    (h : (p.1 : ℤ) - (p.2 : ℤ) = (q.1 : ℤ) - (q.2 : ℤ)) : p = q :=
  Prod.swap_injective <| lam.injOn_cellContent (isAddableCorner_iff_isAddable_swap.mp hp)
    (isAddableCorner_iff_isAddable_swap.mp hq) (by simpa [Prod.swap, cellContent_def] using h)
/-- The Young diagram obtained from `lam` by adding the addable box with bottom-left corner
`p = (x, y)` (Mathlib cell `(y, x)`). -/
def addCorner (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) : YoungDiagram where
  cells := insert (p.2, p.1) lam.cells
  isLowerSet := by simpa using (isAddableCorner_iff_isLowerSet.mp hp).2
theorem addCorner_eq_addCell (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) :
    addCorner lam p hp = lam.addCell p.swap :=
  YoungDiagram.ext (isAddableCorner_iff_isAddable_swap.mp hp).cells_addCell_eq_insert.symm
@[simp, grind =] theorem cells_addCorner (lam : YoungDiagram) (p : ℕ × ℕ)
    (hp : IsAddableCorner lam p) : (addCorner lam p hp).cells = insert (p.2, p.1) lam.cells := rfl
@[simp, grind =] theorem mem_addCorner_iff {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) {c : ℕ × ℕ} :
    c ∈ addCorner lam p hp ↔ c = (p.2, p.1) ∨ c ∈ lam := by
  rw [← mem_cells, cells_addCorner, Finset.mem_insert, mem_cells]
@[simp, grind =] theorem card_addCorner (lam : YoungDiagram) (p : ℕ × ℕ)
    (hp : IsAddableCorner lam p) : (addCorner lam p hp).card = lam.card + 1 := by
  rw [addCorner_eq_addCell, (isAddableCorner_iff_isAddable_swap.mp hp).card_addCell]
theorem lt_addCorner (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) :
    lam < addCorner lam p hp := by
  refine lt_of_le_of_ne (fun c hc ↦ (mem_addCorner_iff hp).mpr (Or.inr hc)) fun h ↦ ?_
  have hcard := congrArg YoungDiagram.card h; rw [card_addCorner] at hcard; omega
theorem rowLen_addCorner (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) (y : ℕ) :
    (addCorner lam p hp).rowLen y = if p.2 = y then lam.rowLen y + 1 else lam.rowLen y := by
  rw [addCorner_eq_addCell, (isAddableCorner_iff_isAddable_swap.mp hp).rowLen_addCell]; rfl
theorem colLen_addCorner (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) (x : ℕ) :
    (addCorner lam p hp).colLen x = if p.1 = x then lam.colLen x + 1 else lam.colLen x := by
  rw [addCorner_eq_addCell, (isAddableCorner_iff_isAddable_swap.mp hp).colLen_addCell]; rfl
/-- Finite set of all bottom-left addable corners `(x, y)` of `lam`. -/
def addableCorners (lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  lam.addables.map ⟨Prod.swap, Prod.swap_injective⟩
@[simp, grind =] theorem mem_addableCorners {lam : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ addableCorners lam ↔ IsAddableCorner lam p := by
  rw [addableCorners, Finset.mem_map, isAddableCorner_iff_isAddable_swap]
  exact ⟨fun ⟨q, hq, hswap⟩ ↦ hswap ▸ mem_addables.mp hq,
    fun hp ↦ ⟨p.swap, mem_addables.mpr hp, Prod.swap_swap p⟩⟩
theorem addableCorners_subset_Icc (lam : YoungDiagram) :
    addableCorners lam ⊆ Finset.Icc (0, 0) (lam.rowLen 0, lam.colLen 0) := fun p hp ↦ by
  have had := isAddableCorner_iff_isAddable_swap.mp (mem_addableCorners.mp hp)
  rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩,
    ⟨had.snd_eq_rowLen.trans_le (lam.rowLen_anti 0 p.2 (Nat.zero_le _)), had.fst_le_colLen_zero⟩⟩
/-- `(0, lam.colLen 0)` is always an addable corner of `lam`. -/
theorem isAddableCorner_zero_colLen_zero (lam : YoungDiagram) :
    IsAddableCorner lam (0, lam.colLen 0) := by
  rw [isAddableCorner_def]; refine ⟨(lam.rowLen_eq_zero_of_colLen_le le_rfl).symm, ?_⟩
  rcases Nat.eq_zero_or_pos (lam.colLen 0) with h0 | hpos
  · exact Or.inl h0
  · have hmem : (lam.colLen 0 - 1, 0) ∈ lam := mem_iff_lt_colLen.mpr (by omega)
    exact Or.inr (mem_iff_lt_rowLen.mp hmem)
theorem addableCorners_nonempty (lam : YoungDiagram) : (addableCorners lam).Nonempty :=
  ⟨(0, lam.colLen 0), mem_addableCorners.mpr (isAddableCorner_zero_colLen_zero lam)⟩
/-- Minimum of $s x + r y$ over all addable corners `(x, y)` of `lam`. -/
def minAddableWeight (r s : ℕ) (lam : YoungDiagram) : ℕ :=
  ((addableCorners lam).image fun q ↦ s * q.1 + r * q.2).min'
    ((addableCorners_nonempty lam).image _)
theorem minAddableWeight_le (r s : ℕ) {lam : YoungDiagram} {q : ℕ × ℕ}
    (hq : IsAddableCorner lam q) :
    minAddableWeight r s lam ≤ s * q.1 + r * q.2 :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_addableCorners.mpr hq))
theorem exists_isAddableCorner_minAddableWeight (r s : ℕ) (lam : YoungDiagram) :
    ∃ p, IsAddableCorner lam p ∧ s * p.1 + r * p.2 = minAddableWeight r s lam := by
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((addableCorners lam).image fun q ↦ s * q.1 + r * q.2)
      ((addableCorners_nonempty lam).image _))
  exact ⟨p, mem_addableCorners.mp hp, heq⟩

/-- An addable corner `p` is $<_{r,s,c}$-minimal among addable corners of `lam` iff
`s * p.1 + r * p.2 = lam.minAddableWeight r s` and `p.1 - p.2` is minimal among addable corners in
the same `(v, [i])` class. -/
theorem forall_not_rscPointLt_iff_minAddableWeight {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ↔
      s * p.1 + r * p.2 = minAddableWeight r s lam ∧
        ∀ q, IsAddableCorner lam q → s * q.1 + r * q.2 = minAddableWeight r s lam →
          (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ZMod c) = (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod c) →
          (p.1 : ℤ) - (p.2 : ℤ) ≤ (q.1 : ℤ) - (q.2 : ℤ) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hwt, hdiag⟩ q hq hlt ↦ ?_⟩
  · have hwt : s * p.1 + r * p.2 = minAddableWeight r s lam := by
      refine le_antisymm ?_ (minAddableWeight_le r s hp)
      obtain ⟨p₀, hp₀, hp₀_wt⟩ := exists_isAddableCorner_minAddableWeight r s lam
      have := hmin p₀ hp₀; rw [rscPointLt_def] at this; omega
    exact ⟨hwt, fun q hq hq_wt hmod ↦ not_lt.mp fun hlt ↦
      hmin q hq (Or.inr ⟨hq_wt.trans hwt.symm, hmod, hlt⟩)⟩
  · rcases hlt with h1 | ⟨heq, hmod, hd⟩
    · have := minAddableWeight_le r s hq; omega
    · have := hdiag q hq (heq.trans hwt) hmod; omega

/-- Successor relation $\lambda' >'_{r,s,c} \lambda$ obtained by adding a $<_{r,s,c}$-minimal
addable corner box to `lam`. -/
def IsRscSucc (r s c : ℕ) (lam lam' : YoungDiagram) : Prop :=
  ∃ p, ∃ hp : IsAddableCorner lam p,
    (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧ lam' = addCorner lam p hp
theorem isRscSucc_def (r s c : ℕ) (lam lam' : YoungDiagram) :
    IsRscSucc r s c lam lam' ↔
      ∃ p, ∃ hp : IsAddableCorner lam p,
        (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧ lam' = addCorner lam p hp :=
  Iff.rfl
theorem isRscSucc_iff_minAddableWeight {r s c : ℕ} {lam lam' : YoungDiagram} :
    IsRscSucc r s c lam lam' ↔
      ∃ p, ∃ hp : IsAddableCorner lam p,
        s * p.1 + r * p.2 = minAddableWeight r s lam ∧
          (∀ q, IsAddableCorner lam q → s * q.1 + r * q.2 = minAddableWeight r s lam →
            (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ZMod c) = (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod c) →
            (p.1 : ℤ) - (p.2 : ℤ) ≤ (q.1 : ℤ) - (q.2 : ℤ)) ∧
          lam' = addCorner lam p hp := by
  rw [isRscSucc_def]; refine exists_congr fun p ↦ exists_congr fun hp ↦ ?_
  rw [forall_not_rscPointLt_iff_minAddableWeight hp, and_assoc]
theorem IsRscSucc.lt {r s c : ℕ} {lam lam' : YoungDiagram} (h : IsRscSucc r s c lam lam') :
    lam < lam' := by obtain ⟨p, hp, _, rfl⟩ := h; exact lt_addCorner lam p hp
theorem IsRscSucc.le {r s c : ℕ} {lam lam' : YoungDiagram} (h : IsRscSucc r s c lam lam') :
    lam ≤ lam' := h.lt.le
theorem IsRscSucc.card_eq {r s c : ℕ} {lam lam' : YoungDiagram} (h : IsRscSucc r s c lam lam') :
    lam'.card = lam.card + 1 := by obtain ⟨p, hp, _, rfl⟩ := h; exact card_addCorner lam p hp

/-- Every Young diagram `lam` admits at least one $<'_{r,s,c}$-successor. -/
theorem exists_isRscSucc (r s c : ℕ) (lam : YoungDiagram) :
    ∃ lam', IsRscSucc r s c lam lam' := by
  obtain ⟨p₀, hp₀, hp₀_wt⟩ := exists_isAddableCorner_minAddableWeight r s lam
  let S := (addableCorners lam).filter fun q ↦ s * q.1 + r * q.2 = minAddableWeight r s lam
  have hS : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨mem_addableCorners.mpr hp₀, hp₀_wt⟩⟩
  obtain ⟨p, hpS, hp_min⟩ := S.exists_min_image (fun q ↦ (q.1 : ℤ) - (q.2 : ℤ)) hS
  obtain ⟨hp_mem, hp_wt⟩ := Finset.mem_filter.mp hpS
  have hp := mem_addableCorners.mp hp_mem
  exact ⟨addCorner lam p hp, isRscSucc_iff_minAddableWeight.mpr ⟨p, hp, hp_wt,
    fun q hq hq_wt _ ↦ hp_min q (Finset.mem_filter.mpr ⟨mem_addableCorners.mpr hq, hq_wt⟩), rfl⟩⟩

/-- Every Young diagram `lam` admits an `IsRscSucc r s c` chain of any prescribed length `m`. -/
theorem exists_isRscSucc_chain (r s c : ℕ) (lam : YoungDiagram) (m : ℕ) :
    ∃ seq : Fin (m + 1) → YoungDiagram,
      seq 0 = lam ∧ ∀ j : Fin m, IsRscSucc r s c (seq j.castSucc) (seq j.succ) := by
  let f : ℕ → YoungDiagram := Nat.rec lam fun _ cur ↦ (exists_isRscSucc r s c cur).choose
  exact ⟨fun i ↦ f i.1, rfl, fun j ↦ (exists_isRscSucc r s c (f j.1)).choose_spec⟩

/-- Strict partial order $\lambda <_{r,s,c} \mu$ on Young diagrams, defined as the transitive
closure of `IsRscSucc r s c`. -/
def RscLt (r s c : ℕ) : YoungDiagram → YoungDiagram → Prop :=
  Relation.TransGen (IsRscSucc r s c)
/-- Reflexive-transitive order $\lambda \le_{r,s,c} \mu$ on Young diagrams. -/
def RscLe (r s c : ℕ) : YoungDiagram → YoungDiagram → Prop :=
  Relation.ReflTransGen (IsRscSucc r s c)
theorem rscLt_def (r s c : ℕ) (lam μ : YoungDiagram) :
    RscLt r s c lam μ ↔ Relation.TransGen (IsRscSucc r s c) lam μ := Iff.rfl
theorem rscLe_def (r s c : ℕ) (lam μ : YoungDiagram) :
    RscLe r s c lam μ ↔ Relation.ReflTransGen (IsRscSucc r s c) lam μ := Iff.rfl

/-- If $\lambda <_{r,s,c} \mu$, then `lam` is strictly contained in `μ`. -/
theorem RscLt.lt {r s c : ℕ} {lam μ : YoungDiagram} (h : RscLt r s c lam μ) : lam < μ := by
  induction h with
  | single hs => exact hs.lt
  | tail _ hs ih => exact ih.trans hs.lt
theorem RscLt.card_lt {r s c : ℕ} {lam μ : YoungDiagram} (h : RscLt r s c lam μ) :
    lam.card < μ.card := Finset.card_lt_card h.lt
theorem rscLt_irrefl (r s c : ℕ) (lam : YoungDiagram) : ¬ RscLt r s c lam lam :=
  fun h ↦ lt_irrefl _ h.lt
theorem RscLt.trans {r s c : ℕ} {lam μ ν : YoungDiagram}
    (h₁ : RscLt r s c lam μ) (h₂ : RscLt r s c μ ν) : RscLt r s c lam ν :=
  Relation.TransGen.trans h₁ h₂
/-- `RscLt r s c` is a strict partial order on `YoungDiagram`. -/
instance instIsStrictOrderRscLt (r s c : ℕ) : IsStrictOrder YoungDiagram (RscLt r s c) where
  irrefl := rscLt_irrefl r s c
  trans _ _ _ := RscLt.trans

@[refl] theorem RscLe.refl (r s c : ℕ) (lam : YoungDiagram) : RscLe r s c lam lam :=
  Relation.ReflTransGen.refl
theorem RscLe.trans {r s c : ℕ} {lam μ ν : YoungDiagram}
    (h₁ : RscLe r s c lam μ) (h₂ : RscLe r s c μ ν) : RscLe r s c lam ν :=
  Relation.ReflTransGen.trans h₁ h₂
theorem RscLe.le {r s c : ℕ} {lam μ : YoungDiagram} (h : RscLe r s c lam μ) : lam ≤ μ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.le
theorem RscLe.antisymm {r s c : ℕ} {lam μ : YoungDiagram}
    (h₁ : RscLe r s c lam μ) (h₂ : RscLe r s c μ lam) : lam = μ :=
  le_antisymm h₁.le h₂.le
theorem rscLe_iff_eq_or_rscLt {r s c : ℕ} {lam μ : YoungDiagram} :
    RscLe r s c lam μ ↔ lam = μ ∨ RscLt r s c lam μ := by
  rw [rscLe_def, rscLt_def, Relation.reflTransGen_iff_eq_or_transGen, eq_comm]

private theorem rowLen_ofRowLens_eq {w : List ℕ} {hw : w.SortedGE} (y : ℕ) :
    (ofRowLens w hw).rowLen y = w.getD y 0 := by
  by_cases hy : y < w.length
  · rw [List.getD_eq_getElem _ _ hy]; exact rowLen_ofRowLens ⟨y, hy⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hy)]
    by_contra h0
    have hm : (y, 0) ∈ ofRowLens w hw := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
    rw [mem_ofRowLens] at hm; exact hy hm.1

private theorem isAddableCorner_ofRowLens_iff {w : List ℕ} {hw : w.SortedGE} {p : ℕ × ℕ} :
    IsAddableCorner (ofRowLens w hw) p ↔
      p.1 = w.getD p.2 0 ∧ (p.2 = 0 ∨ p.1 < w.getD (p.2 - 1) 0) := by
  rw [isAddableCorner_def, rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]

/-- For `(r, s, c) = (3, 2, 2)`, `(3, 1)` has `(3, 2)` as its unique $<'_{3,2,2}$-successor. -/
theorem isRscSucc_three_two_two_three_one_iff (μ : YoungDiagram) :
    IsRscSucc 3 2 2 (ofRowLens [3, 1] (by decide)) μ ↔ μ = ofRowLens [3, 2] (by decide) := by
  have hmem : ∀ q, IsAddableCorner (ofRowLens [3, 1] (by decide)) q ↔
      q = (3, 0) ∨ q = (1, 1) ∨ q = (0, 2) := fun ⟨x, y⟩ ↦ by
    rw [isAddableCorner_ofRowLens_iff]; rcases y with _ | _ | _ | y' <;> simp [List.getD]; omega
  have hp11 : IsAddableCorner (ofRowLens [3, 1] (by decide)) (1, 1) :=
    (hmem (1, 1)).mpr (Or.inr (Or.inl rfl))
  have hadd : addCorner (ofRowLens [3, 1] (by decide)) (1, 1) hp11 =
      ofRowLens [3, 2] (by decide) := YoungDiagram.ext (by rw [cells_addCorner]; decide)
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hmin, rfl⟩; rcases (hmem p).mp hp with rfl | rfl | rfl
    · exact absurd (Or.inl (by decide) : rscPointLt 3 2 2 (1, 1) (3, 0)) (hmin (1, 1) hp11)
    · exact hadd
    · exact absurd (Or.inl (by decide) : rscPointLt 3 2 2 (1, 1) (0, 2)) (hmin (1, 1) hp11)
  · rintro rfl; refine ⟨(1, 1), hp11, fun q hq ↦ ?_, hadd.symm⟩
    rcases (hmem q).mp hq with rfl | rfl | rfl <;> rw [rscPointLt_def] <;> decide
/-- For `(r, s, c) = (3, 2, 2)`, `(3, 2)` has two distinct $<'_{3,2,2}$-successors `(4, 2)` and
`(3, 2, 1)`, witnessing non-uniqueness of successors. -/
theorem isRscSucc_three_two_two_three_two_iff (μ : YoungDiagram) :
    IsRscSucc 3 2 2 (ofRowLens [3, 2] (by decide)) μ ↔
      μ = ofRowLens [4, 2] (by decide) ∨ μ = ofRowLens [3, 2, 1] (by decide) := by
  have hmem : ∀ q, IsAddableCorner (ofRowLens [3, 2] (by decide)) q ↔
      q = (3, 0) ∨ q = (2, 1) ∨ q = (0, 2) := fun ⟨x, y⟩ ↦ by
    rw [isAddableCorner_ofRowLens_iff]; rcases y with _ | _ | _ | y' <;> simp [List.getD] <;> omega
  have hp30 : IsAddableCorner (ofRowLens [3, 2] (by decide)) (3, 0) :=
    (hmem (3, 0)).mpr (Or.inl rfl)
  have hp02 : IsAddableCorner (ofRowLens [3, 2] (by decide)) (0, 2) :=
    (hmem (0, 2)).mpr (Or.inr (Or.inr rfl))
  have hadd30 : addCorner (ofRowLens [3, 2] (by decide)) (3, 0) hp30 =
      ofRowLens [4, 2] (by decide) := YoungDiagram.ext (by rw [cells_addCorner]; decide)
  have hadd02 : addCorner (ofRowLens [3, 2] (by decide)) (0, 2) hp02 =
      ofRowLens [3, 2, 1] (by decide) := YoungDiagram.ext (by rw [cells_addCorner]; decide)
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hmin, rfl⟩; rcases (hmem p).mp hp with rfl | rfl | rfl
    · exact Or.inl hadd30
    · exact absurd (Or.inl (by decide) : rscPointLt 3 2 2 (3, 0) (2, 1)) (hmin (3, 0) hp30)
    · exact Or.inr hadd02
  · rintro (rfl | rfl)
    · refine ⟨(3, 0), hp30, fun q hq ↦ ?_, hadd30.symm⟩
      rcases (hmem q).mp hq with rfl | rfl | rfl <;> rw [rscPointLt_def] <;> decide
    · refine ⟨(0, 2), hp02, fun q hq ↦ ?_, hadd02.symm⟩
      rcases (hmem q).mp hq with rfl | rfl | rfl <;> rw [rscPointLt_def] <;> decide
/-- Containment does not imply $<_{r,s,c}$: `(3, 1) < (4, 1)` as Young diagrams, whereas
`¬ RscLt 3 2 2 (3, 1) (4, 1)`. -/
theorem lt_and_not_rscLt_three_two_two_three_one_four_one :
    ofRowLens [3, 1] (by decide) < ofRowLens [4, 1] (by decide) ∧
      ¬ RscLt 3 2 2 (ofRowLens [3, 1] (by decide)) (ofRowLens [4, 1] (by decide)) := by
  refine ⟨show (ofRowLens [3, 1] (by decide)).cells ⊂ (ofRowLens [4, 1] (by decide)).cells
      by decide, fun hlt ↦ ?_⟩
  rcases Relation.TransGen.head'_iff.mp hlt with ⟨ν, hsucc, hrest⟩
  have hν : ν = ofRowLens [3, 2] (by decide) := (isRscSucc_three_two_two_three_one_iff ν).mp hsucc
  subst hν; rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrest with hEq | hmore
  · exact absurd (congrArg YoungDiagram.cells hEq) (by decide)
  · have hc1 : (ofRowLens [3, 2] (by decide)).card = 5 := by decide
    have hc2 : (ofRowLens [4, 1] (by decide)).card = 5 := by decide
    have := RscLt.card_lt hmore; omega
/-- A Young diagram `μ` is an **accumulation point** for $>_{r,s,c}$ if every strict subdiagram
`lam < μ` satisfies `RscLt r s c lam μ`. -/
def IsRscAccumulationPoint (r s c : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ lam, lam < μ → RscLt r s c lam μ
theorem isRscAccumulationPoint_def (r s c : ℕ) (μ : YoungDiagram) :
    IsRscAccumulationPoint r s c μ ↔ ∀ lam, lam < μ → RscLt r s c lam μ := Iff.rfl
@[simp, grind =] theorem isRscAccumulationPoint_iff {r s c : ℕ} {μ : YoungDiagram} :
    IsRscAccumulationPoint r s c μ ↔ ∀ lam, lam < μ → RscLt r s c lam μ := Iff.rfl
theorem IsRscAccumulationPoint.rscLe_of_le {r s c : ℕ} {lam μ : YoungDiagram}
    (hacc : IsRscAccumulationPoint r s c μ) (hle : lam ≤ μ) : RscLe r s c lam μ := by
  rw [rscLe_iff_eq_or_rscLt]; exact (eq_or_lt_of_le hle).imp id (hacc lam)

/-! ### 4. The accumulation points $\lambda_{r,s,k}$ -/

/-- The Young diagram $\lambda_{r,s,k}$ consisting of all boxes `(y, x)` whose top-right corner
`(x + 1, y + 1)` lies on or below $s X + r Y = k$ (returning `⊥` if `r = 0` or `s = 0`). -/
def rskDiagram (r s k : ℕ) : YoungDiagram :=
  if h : 0 < r ∧ 0 < s then
    { cells := (Finset.range k ×ˢ Finset.range k).filter fun c ↦ s * (c.2 + 1) + r * (c.1 + 1) ≤ k
      isLowerSet := fun a b hba ha ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
        have hle : s * (b.2 + 1) + r * (b.1 + 1) ≤ s * (a.2 + 1) + r * (a.1 + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left s (Nat.add_le_add_right hba.2 1))
            (Nat.mul_le_mul_left r (Nat.add_le_add_right hba.1 1))
        have h1 : 1 * (b.1 + 1) ≤ r * (b.1 + 1) := Nat.mul_le_mul_right _ h.1
        have h2 : 1 * (b.2 + 1) ≤ s * (b.2 + 1) := Nat.mul_le_mul_right _ h.2
        exact ⟨⟨by omega, by omega⟩, hle.trans ha.2⟩ }
  else ⊥
theorem cells_rskDiagram (r s k : ℕ) : (rskDiagram r s k).cells =
    if 0 < r ∧ 0 < s then
      (Finset.range k ×ˢ Finset.range k).filter fun c ↦ s * (c.2 + 1) + r * (c.1 + 1) ≤ k
    else ∅ := by unfold rskDiagram; split_ifs <;> rfl
theorem rskDiagram_of_eq_zero {r s : ℕ} (h : r = 0 ∨ s = 0) (k : ℕ) : rskDiagram r s k = ⊥ := by
  unfold rskDiagram; exact dite_eq_right (by rcases h with rfl | rfl <;> omega)
@[simp, grind =] theorem rskDiagram_zero_left (s k : ℕ) : rskDiagram 0 s k = ⊥ :=
  rskDiagram_of_eq_zero (Or.inl rfl) k
@[simp, grind =] theorem rskDiagram_zero_right (r k : ℕ) : rskDiagram r 0 k = ⊥ :=
  rskDiagram_of_eq_zero (Or.inr rfl) k
@[simp, grind =] theorem rskDiagram_zero (r s : ℕ) : rskDiagram r s 0 = ⊥ := by
  ext c; simp [cells_rskDiagram]
/-- For `0 < r` and `0 < s`, `(y, x) ∈ rskDiagram r s k` iff `s * (x + 1) + r * (y + 1) ≤ k`. -/
@[simp, grind =] theorem mem_rskDiagram_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {k : ℕ}
    {p : ℕ × ℕ} : p ∈ rskDiagram r s k ↔ s * (p.2 + 1) + r * (p.1 + 1) ≤ k := by
  rw [← mem_cells, cells_rskDiagram, ite_eq_left ⟨hr, hs⟩]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  have hy : 1 * (p.1 + 1) ≤ r * (p.1 + 1) := Nat.mul_le_mul_right _ hr
  have hx : 1 * (p.2 + 1) ≤ s * (p.2 + 1) := Nat.mul_le_mul_right _ hs
  omega
/-- Row-length formula for `rskDiagram r s k` when `0 < r` and `0 < s`. -/
theorem rowLen_rskDiagram {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (k y : ℕ) :
    (rskDiagram r s k).rowLen y = if r * (y + 1) ≤ k then (k - r * (y + 1)) / s else 0 := by
  refine eq_of_forall_lt_iff fun x ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_rskDiagram_iff hr hs]; dsimp only; split_ifs with hy
  · rw [show x < (k - r * (y + 1)) / s ↔ x + 1 ≤ (k - r * (y + 1)) / s by omega,
      Nat.le_div_iff_mul_le hs, mul_comm (x + 1) s]; omega
  · simp only [Nat.not_lt_zero, iff_false]; omega
/-- Column-length formula for `rskDiagram r s k` when `0 < r` and `0 < s`. -/
theorem colLen_rskDiagram {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (k x : ℕ) :
    (rskDiagram r s k).colLen x = if s * (x + 1) ≤ k then (k - s * (x + 1)) / r else 0 := by
  refine eq_of_forall_lt_iff fun y ↦ ?_
  rw [← mem_iff_lt_colLen, mem_rskDiagram_iff hr hs]; dsimp only; split_ifs with hx
  · rw [show y < (k - s * (x + 1)) / r ↔ y + 1 ≤ (k - s * (x + 1)) / r by omega,
      Nat.le_div_iff_mul_le hr, mul_comm (y + 1) r]; omega
  · simp only [Nat.not_lt_zero, iff_false]; omega
@[simp, grind =] theorem transpose_rskDiagram (r s k : ℕ) :
    (rskDiagram r s k).transpose = rskDiagram s r k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · ext ⟨y, x⟩; simp
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · ext ⟨y, x⟩; simp
    · ext ⟨y, x⟩
      simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_rskDiagram_iff hr hs,
        mem_rskDiagram_iff hs hr]; omega
theorem rskDiagram_mono (r s : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    rskDiagram r s k₁ ≤ rskDiagram r s k₂ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact fun _ hp ↦ (mem_rskDiagram_iff hr hs).mpr (((mem_rskDiagram_iff hr hs).mp hp).trans hk)
/-- For every Young diagram `lam` and positive `r, s, c`, there exists `k₁ > 0` divisible by `c`
such that `lam < rskDiagram r s (r * s * k₁)`. -/
theorem exists_dvd_lt_rskDiagram {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (lam : YoungDiagram) :
    ∃ k₁ : ℕ, c ∣ k₁ ∧ 0 < k₁ ∧ lam < rskDiagram r s (r * s * k₁) := by
  let m := lam.rowLen 0 + lam.colLen 0 + 2
  let k₁ := c * m
  have hm_le : m ≤ k₁ := Nat.le_mul_of_pos_left m hc
  have hs_le : s ≤ r * s := Nat.le_mul_of_pos_left s hr
  have hr_le : r ≤ r * s := Nat.le_mul_of_pos_right r hs
  refine ⟨k₁, ⟨m, rfl⟩, Nat.mul_pos hc (by omega), lt_of_le_of_ne ?_ ?_⟩
  · intro ⟨y, x⟩ hmem
    rw [mem_rskDiagram_iff hr hs]
    have hx : x < lam.rowLen 0 :=
      (mem_iff_lt_rowLen.mp hmem).trans_le (lam.rowLen_anti 0 y (Nat.zero_le y))
    have hy : y < lam.colLen 0 := lam.lt_colLen_zero_of_mem hmem
    calc
      s * (x + 1) + r * (y + 1)
          ≤ (r * s) * (x + 1) + (r * s) * (y + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hs_le) (Nat.mul_le_mul_right _ hr_le)
      _ = r * s * (x + 1 + (y + 1)) := (Nat.mul_add _ _ _).symm
      _ ≤ r * s * m := Nat.mul_le_mul_left _ (by omega)
      _ ≤ r * s * k₁ := Nat.mul_le_mul_left _ hm_le
  · intro heq
    have hnot : (0, lam.rowLen 0) ∉ lam := by simp [mem_iff_lt_rowLen]
    have hmem : (0, lam.rowLen 0) ∈ rskDiagram r s (r * s * k₁) := by
      rw [mem_rskDiagram_iff hr hs]; dsimp only
      calc
        s * (lam.rowLen 0 + 1) + r * 1
            ≤ (r * s) * (lam.rowLen 0 + 1) + (r * s) * 1 :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hs_le) (Nat.mul_le_mul_right _ hr_le)
        _ = r * s * (lam.rowLen 0 + 2) := by ring
        _ ≤ r * s * m := Nat.mul_le_mul_left _ (by omega)
        _ ≤ r * s * k₁ := Nat.mul_le_mul_left _ hm_le
    exact hnot (heq ▸ hmem)

/-- If `0 < r`, `0 < s`, `μ < rskDiagram r s k`, and `μ'` is a $<'_{r,s,c}$-successor of `μ`, then
`μ' ≤ rskDiagram r s k`. -/
theorem le_rskDiagram_of_lt_of_isRscSucc {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {μ μ' : YoungDiagram} (hμ : μ < rskDiagram r s k) (hsucc : IsRscSucc r s c μ μ') :
    μ' ≤ rskDiagram r s k := by
  have hdiff : ((rskDiagram r s k).cells.filter (· ∉ μ)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hμ.not_ge fun c hc ↦ of_not_not (hemp hc)
  obtain ⟨⟨y₁, x₁⟩, hd_mem, hd_min⟩ :=
    ((rskDiagram r s k).cells.filter (· ∉ μ)).exists_min_image (fun d ↦ d.1 + d.2) hdiff
  obtain ⟨hd_rsk, hd_not⟩ := Finset.mem_filter.mp hd_mem
  have hd_le : s * (x₁ + 1) + r * (y₁ + 1) ≤ k :=
    (mem_rskDiagram_iff hr hs).mp ((mem_cells _).mp hd_rsk)
  have hadd₁ : IsAddableCorner μ (x₁, y₁) := by
    rw [isAddableCorner_iff_isAddable_swap, Prod.swap_prod_mk, isAddable_def]
    refine ⟨hd_not, fun d hd_lt ↦ ?_⟩
    have hd'_rsk : d ∈ (rskDiagram r s k).cells :=
      (mem_cells _).mpr ((rskDiagram r s k).isLowerSet hd_lt.le ((mem_cells _).mp hd_rsk))
    have hsum_lt : d.1 + d.2 < y₁ + x₁ := by
      rcases Prod.lt_iff.mp hd_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> omega
    by_contra hd'_not
    have := hd_min d (Finset.mem_filter.mpr ⟨hd'_rsk, hd'_not⟩); omega
  obtain ⟨⟨x₂, y₂⟩, hp₂, hmin₂, rfl⟩ := hsucc
  have hnot_lt := hmin₂ (x₁, y₁) hadd₁
  simp only [rscPointLt_def] at hnot_lt
  have hwt_le : s * x₂ + r * y₂ ≤ s * x₁ + r * y₁ := by omega
  have hp₂_rsk : (y₂, x₂) ∈ rskDiagram r s k := by
    rw [mem_rskDiagram_iff hr hs]; dsimp only
    calc
      s * (x₂ + 1) + r * (y₂ + 1) = (s * x₂ + r * y₂) + s + r := by ring
      _ ≤ (s * x₁ + r * y₁) + s + r := by omega
      _ = s * (x₁ + 1) + r * (y₁ + 1) := by ring
      _ ≤ k := hd_le
  intro c hc
  rcases (mem_addCorner_iff hp₂).mp hc with rfl | hcμ
  · exact hp₂_rsk
  · exact hμ.le hcμ

/-- For `0 < r` and `0 < s`, every diagram `rskDiagram r s k` is an accumulation point for
$>_{r,s,c}$. -/
theorem isRscAccumulationPoint_rskDiagram {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c k : ℕ) :
    IsRscAccumulationPoint r s c (rskDiagram r s k) := by
  suffices ∀ n : ℕ, ∀ lam : YoungDiagram, lam < rskDiagram r s k →
      (rskDiagram r s k).card - lam.card = n + 1 → RscLt r s c lam (rskDiagram r s k) by
    intro lam hlt
    have hcard : lam.card < (rskDiagram r s k).card := Finset.card_lt_card hlt
    exact this ((rskDiagram r s k).card - lam.card - 1) lam hlt (by omega)
  intro n; induction n with
  | zero =>
    intro lam hlt hdiff
    obtain ⟨lam', hsucc⟩ := exists_isRscSucc r s c lam
    have hle : lam' ≤ rskDiagram r s k := le_rskDiagram_of_lt_of_isRscSucc hr hs hlt hsucc
    have hcard_lt : lam.card < (rskDiagram r s k).card := Finset.card_lt_card hlt
    have hcard_eq : lam'.card = (rskDiagram r s k).card := by rw [hsucc.card_eq]; omega
    have heq : lam' = rskDiagram r s k :=
      YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle hcard_eq.ge)
    exact heq ▸ Relation.TransGen.single hsucc
  | succ n ih =>
    intro lam hlt hdiff
    obtain ⟨lam', hsucc⟩ := exists_isRscSucc r s c lam
    have hle : lam' ≤ rskDiagram r s k := le_rskDiagram_of_lt_of_isRscSucc hr hs hlt hsucc
    have hcard_lt : lam.card < (rskDiagram r s k).card := Finset.card_lt_card hlt
    have hcard_lam' : lam'.card < (rskDiagram r s k).card := by rw [hsucc.card_eq]; omega
    have hlt' : lam' < rskDiagram r s k :=
      lt_of_le_of_ne hle fun heq ↦ hcard_lam'.ne (congrArg YoungDiagram.card heq)
    exact Relation.TransGen.head hsucc (ih lam' hlt' (by rw [hsucc.card_eq]; omega))

/-- When `r = s = 1` and `c = 2`, the column diagram `(1, 1)` is an accumulation point for
$>_{1,1,2}$. -/
theorem isRscAccumulationPoint_one_one_two_colTwo :
    IsRscAccumulationPoint 1 1 2 (ofRowLens [1, 1] (by decide)) := by
  set d1 := ofRowLens [1] (by decide)
  set d11 := ofRowLens [1, 1] (by decide)
  have hsucc0 : IsRscSucc 1 1 2 ⊥ d1 := by
    have hp00 : IsAddableCorner (⊥ : YoungDiagram) (0, 0) :=
      (isAddableCorner_def _ _).mpr ⟨(rowLen_bot 0).symm, Or.inl rfl⟩
    refine ⟨(0, 0), hp00, fun ⟨x, y⟩ hq ↦ ?_, YoungDiagram.ext (by rw [cells_addCorner]; decide)⟩
    rw [isAddableCorner_def, rowLen_bot, rowLen_bot] at hq
    obtain ⟨rfl, rfl | hlt⟩ := hq
    · exact rscPointLt_irrefl 1 1 2 (0, 0)
    · exact absurd hlt (Nat.not_lt_zero _)
  have hsucc1 : IsRscSucc 1 1 2 d1 d11 := by
    have hmem_d1 : ∀ q, IsAddableCorner d1 q ↔ q = (1, 0) ∨ q = (0, 1) := fun ⟨x, y⟩ ↦ by
      rw [isAddableCorner_ofRowLens_iff]; rcases y with _ | _ | y' <;> simp [List.getD]
    have hp01 : IsAddableCorner d1 (0, 1) := (hmem_d1 (0, 1)).mpr (Or.inr rfl)
    refine ⟨(0, 1), hp01, fun q hq ↦ ?_, YoungDiagram.ext (by rw [cells_addCorner]; decide)⟩
    rcases (hmem_d1 q).mp hq with rfl | rfl <;> rw [rscPointLt_def] <;> decide
  have hcells_d11 : d11.cells = {(0, 0), (1, 0)} := by decide
  have hcells_d1 : d1.cells = {(0, 0)} := by decide
  intro lam hlt
  have hnot10 : (1, 0) ∉ lam := fun h10 ↦ by
    have h00 : (0, 0) ∈ lam := lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le 1, le_rfl⟩) h10
    refine hlt.not_ge fun c hm ↦ ?_
    have hc_mem : c ∈ d11.cells := (mem_cells _).mpr hm
    rw [hcells_d11] at hc_mem
    rcases Finset.mem_insert.mp hc_mem with rfl | h1
    · exact h00
    · exact (Finset.mem_singleton.mp h1) ▸ h10
  by_cases h00 : (0, 0) ∈ lam
  · have heq : lam = d1 := by
      ext c; rw [hcells_d1, Finset.mem_singleton, mem_cells]
      refine ⟨fun hm ↦ ?_, fun h ↦ h ▸ h00⟩
      have hc_mem : c ∈ d11.cells := (mem_cells _).mpr (hlt.le hm)
      rw [hcells_d11] at hc_mem
      exact (Finset.mem_insert.mp hc_mem).resolve_right fun h ↦
        hnot10 ((Finset.mem_singleton.mp h) ▸ hm)
    exact heq ▸ Relation.TransGen.single hsucc1
  · have heq : lam = ⊥ := by
      ext ⟨r, c⟩; simp only [mem_cells, cells_bot, Finset.notMem_empty, iff_false]
      exact fun hm ↦ h00 (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, Nat.zero_le c⟩) hm)
    exact heq ▸ Relation.TransGen.head hsucc0 (Relation.TransGen.single hsucc1)

/-- `(1, 1)` is not equal to `rskDiagram 1 1 k` for any `k : ℕ`, showing that the $\lambda_{r,s,k}$
do not exhaust all accumulation points. -/
theorem forall_ne_rskDiagram_one_one_colTwo (k : ℕ) :
    ofRowLens [1, 1] (by decide) ≠ rskDiagram 1 1 k := fun heq ↦ by
  have h10 : ((1, 0) : ℕ × ℕ) ∈ ofRowLens [1, 1] (by decide) := by decide
  rw [heq, mem_rskDiagram_iff Nat.one_pos Nat.one_pos] at h10
  have h01 : ((0, 1) : ℕ × ℕ) ∈ rskDiagram 1 1 k := by
    rw [mem_rskDiagram_iff Nat.one_pos Nat.one_pos]; omega
  rw [← heq] at h01
  exact absurd h01 (by decide)

/-- If `0 < r`, `0 < s`, and `μ ≤ rskDiagram r s k`, then any $<'_{r,s,c}$-successor chain of
length `m = (rskDiagram r s k).card - μ.card` starting at `μ` terminates at `rskDiagram r s k`. -/
theorem rskDiagram_eq_of_isRscSucc_chain {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {μ : YoungDiagram} (hμ : μ ≤ rskDiagram r s k) {m : ℕ} {seq : Fin (m + 1) → YoungDiagram}
    (h0 : seq 0 = μ) (hm : m = (rskDiagram r s k).card - μ.card)
    (hstep : ∀ j : Fin m, IsRscSucc r s c (seq j.castSucc) (seq j.succ)) :
    seq (Fin.last m) = rskDiagram r s k := by
  have hcard_le : μ.card ≤ (rskDiagram r s k).card := Finset.card_le_card hμ
  have hinv : ∀ i : ℕ, (hi : i ≤ m) →
      (seq ⟨i, Nat.lt_succ_of_le hi⟩).card = μ.card + i ∧
        seq ⟨i, Nat.lt_succ_of_le hi⟩ ≤ rskDiagram r s k := by
    intro i; induction i with
    | zero =>
      intro _; have h0' : seq ⟨0, Nat.succ_pos m⟩ = μ := h0
      exact ⟨by rw [h0', add_zero], h0' ▸ hμ⟩
    | succ i ih =>
      intro hi
      obtain ⟨hcard_i, hle_i⟩ := ih (Nat.le_of_succ_le hi)
      have hlt_card : (seq ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩).card <
          (rskDiagram r s k).card := by omega
      have hlt_i : seq ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ < rskDiagram r s k :=
        lt_of_le_of_ne hle_i fun heq ↦ hlt_card.ne (congrArg YoungDiagram.card heq)
      have hs_i : IsRscSucc r s c (seq ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩)
          (seq ⟨i + 1, Nat.lt_succ_of_le hi⟩) := hstep ⟨i, hi⟩
      exact ⟨by rw [hs_i.card_eq, hcard_i]; omega,
        le_rskDiagram_of_lt_of_isRscSucc hr hs hlt_i hs_i⟩
  obtain ⟨hcard_m, hle_m⟩ := hinv m le_rfl
  have hlast_card : (seq (Fin.last m)).card = (rskDiagram r s k).card := by
    change (seq ⟨m, Nat.lt_succ_self m⟩).card = (rskDiagram r s k).card; omega
  exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle_m hlast_card.ge)

/-- For `0 < r` and `0 < s`, `μ < rskDiagram r s k` iff `RscLt r s c μ (rskDiagram r s k)`. -/
theorem lt_rskDiagram_iff_rscLt {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ) {k : ℕ}
    {μ : YoungDiagram} :
    μ < rskDiagram r s k ↔ RscLt r s c μ (rskDiagram r s k) :=
  ⟨isRscAccumulationPoint_rskDiagram hr hs c k μ, RscLt.lt⟩

/-- For `0 < r` and `0 < s`, `μ ≤ rskDiagram r s k` iff `RscLe r s c μ (rskDiagram r s k)`. -/
theorem le_rskDiagram_iff_rscLe {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ) {k : ℕ}
    {μ : YoungDiagram} :
    μ ≤ rskDiagram r s k ↔ RscLe r s c μ (rskDiagram r s k) :=
  ⟨(isRscAccumulationPoint_rskDiagram hr hs c k).rscLe_of_le, RscLe.le⟩

end Papers.arxiv_2208_09310
end
