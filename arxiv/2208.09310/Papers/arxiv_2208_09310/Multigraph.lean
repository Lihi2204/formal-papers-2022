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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_09310.AbacusCore

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Multigraph $M_{r,s,c}(\lambda)$, Cylindrical Strips, and Core Determination

Formalizes §4.1 (excluding Proposition 4.1, which belongs to `SuccessorDifferences`) of Eve Vidalis,
*A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): the SE directed multigraph
$M_{r,s,c}(\lambda)$ and $(r,s,c)$-tour, incoming/outgoing edge multiplicities and flow
conservation, unique lattice representatives in strips of width $\mathrm{lcm}(c, r + s)$,
and determination of the $c$-core by $M_{r,s,c}(\lambda)$.

Throughout, paper lattice coordinates `(x, y) : ℕ × ℕ` have column `x` and $0$-indexed row `y`, so
`(x, y)` corresponds to Mathlib cell `(y, x) ∈ λ`. Vertex labels lie in `ℤ × ZMod c` (`MrscLabel c`)
so shifted vertex arithmetic $(v - r, i + 1)$ and $(v + s, i + 1)$ avoids truncated subtraction.

## Main declarations

- `MrscLabel`, `mrscVertexMap`, `mrscIntVertexMap`, `MrscEquiv`: vertex label carrier `ℤ × ZMod c`,
  lattice projection $(x, y) \mapsto (s x + r y, [x - y]_c)$, and equivalence $\sim_{r,s,c}$.
- `IsMrscVert`, `MrscVert`, `mrscGraph`, `mrscAmbientGraph`, `mrscHom`, `mrscAmbientHom`,
  `mrscTour`, `isCompleteCircuit_mrscTour`: the SE directed multigraph $M_{r,s,c}(\lambda)$,
  quotient homomorphism $q_{r,s,c}$, and $(r,s,c)$-tour.
- `mrscEin`, `mrscSin`, `mrscEout`, `mrscSout`, `mrscEin_add_mrscSin_eq_mrscEout_add_mrscSout`,
  `SameMrscGraph`, `sameMrscGraph_iff_mrscEin_mrscSin`, `SameMrscGraph.cCore_eq`: incoming/outgoing
  edge multiplicities, flow conservation, multigraph isomorphism, and determination of the $c$-core.
- `existsUnique_lattice_point_mrsc_strip_real`, `existsUnique_lattice_point_mrsc_strip_int`: unique
  lattice representative of each realized vertex in $m \le x - y < m + \mathrm{lcm}(c, r + s)$.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §4.1)

- Unlabelled Def (1238): `MrscLabel`, `mrscVertexMap`, `mrscIntVertexMap`, `MrscEquiv`,
  `IsMrscVert`, `MrscVert`, `mrscGraph`, `mrscAmbientGraph`, `mrscHom`, `mrscTour`,
  `isCompleteCircuit_mrscTour`, `mrscEin`, `mrscSin`, `mrscEout`, `mrscSout`, `SameMrscGraph`,
  `sameMrscGraph_iff_mrscEin_mrscSin`, `sameMrscGraph_iff_mrscEout_mrscSout`.
- Prop `lattice points` (1244): `existsUnique_lattice_point_mrsc_strip_real`,
  `existsUnique_lattice_point_mrsc_strip_int`.
- Unlabelled Rmk (1383): `mrscAmbientGraph_tgt_of_dir_east`, `mrscAmbientGraph_tgt_of_dir_south`,
  `mrscAmbientGraph_dir_eq_east_iff`, `mrscAmbientGraph_dir_eq_south_iff`.
- Prop `independence core` (1392): `card_east_le_eq_sum_mrscEin`, `SameMrscGraph.cCore_eq`.

## Formalization notes
None.
-/

@[expose] public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. The multigraph $M_{r,s,c}(\lambda)$, $(r,s,c)$-tour, and edge multiplicities -/

/-- Ambient vertex label carrier `ℤ × ZMod c` for the multigraph $M_{r,s,c}$. -/
abbrev MrscLabel (c : ℕ) : Type := ℤ × ZMod c
/-- Projection $(x, y) \mapsto (s x + r y, [x - y]_c)$ from $\mathbb{N}^2$ to `ℤ × ZMod c`. -/
def mrscVertexMap (r s c : ℕ) (p : ℕ × ℕ) : ℤ × ZMod c :=
  ((s : ℤ) * p.1 + (r : ℤ) * p.2, (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod c))
theorem mrscVertexMap_def (r s c : ℕ) (p : ℕ × ℕ) : mrscVertexMap r s c p =
    ((s : ℤ) * p.1 + (r : ℤ) * p.2, (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod c)) := rfl
@[simp, grind =] theorem mrscVertexMap_apply (r s c : ℕ) (p : ℕ × ℕ) : mrscVertexMap r s c p =
    ((s : ℤ) * p.1 + (r : ℤ) * p.2, (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod c)) := rfl
/-- Projection $(x, y) \mapsto (s x + r y, [x - y]_c)$ from $\mathbb{Z}^2$ to `ℤ × ZMod c`. -/
def mrscIntVertexMap (r s c : ℕ) (p : ℤ × ℤ) : ℤ × ZMod c :=
  ((s : ℤ) * p.1 + (r : ℤ) * p.2, ((p.1 - p.2 : ℤ) : ZMod c))
theorem mrscIntVertexMap_def (r s c : ℕ) (p : ℤ × ℤ) : mrscIntVertexMap r s c p =
    ((s : ℤ) * p.1 + (r : ℤ) * p.2, ((p.1 - p.2 : ℤ) : ZMod c)) := rfl
@[simp, grind =] theorem mrscIntVertexMap_apply (r s c : ℕ) (p : ℤ × ℤ) : mrscIntVertexMap r s c p =
    ((s : ℤ) * p.1 + (r : ℤ) * p.2, ((p.1 - p.2 : ℤ) : ZMod c)) := rfl
@[simp, grind =] theorem mrscIntVertexMap_natCast (r s c : ℕ) (p : ℕ × ℕ) :
    mrscIntVertexMap r s c (p.1, p.2) = mrscVertexMap r s c p := rfl
theorem mrscVertexMap_fst_nonneg (r s c : ℕ) (p : ℕ × ℕ) : 0 ≤ (mrscVertexMap r s c p).1 := by
  simp only [mrscVertexMap_apply]; positivity
/-- The vertex equivalence relation $(x_1, y_1) \sim_{r,s,c} (x_2, y_2)$ on $\mathbb{N}^2$ defined
by $s x_1 + r y_1 = s x_2 + r y_2$ and $x_1 - y_1 \equiv x_2 - y_2 \pmod{c}$. -/
def MrscEquiv (r s c : ℕ) (p₁ p₂ : ℕ × ℕ) : Prop :=
  s * p₁.1 + r * p₁.2 = s * p₂.1 + r * p₂.2 ∧
    (((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ZMod c) = (((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ZMod c)
theorem mrscEquiv_def (r s c : ℕ) (p₁ p₂ : ℕ × ℕ) : MrscEquiv r s c p₁ p₂ ↔
    s * p₁.1 + r * p₁.2 = s * p₂.1 + r * p₂.2 ∧
      (((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ZMod c) = (((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ZMod c) :=
  Iff.rfl
@[simp, grind =] theorem mrscEquiv_iff_mrscVertexMap_eq {r s c : ℕ} {p₁ p₂ : ℕ × ℕ} :
    MrscEquiv r s c p₁ p₂ ↔ mrscVertexMap r s c p₁ = mrscVertexMap r s c p₂ := by
  rw [mrscEquiv_def, mrscVertexMap_apply, mrscVertexMap_apply, Prod.mk.injEq]
  exact and_congr_left fun _ ↦ by norm_cast
/-- Predicate stating that `u : ℤ × ZMod c` lies in the vertex set of $M_{r,s,c}(\lambda)$. -/
def IsMrscVert (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : Prop :=
  ∃ p : BoundaryVert lam, mrscVertexMap r s c p.1 = u
theorem isMrscVert_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsMrscVert r s c lam u ↔ ∃ p : BoundaryVert lam, mrscVertexMap r s c p.1 = u := Iff.rfl
/-- Every active vertex `(v, i)` of $M_{r,s,c}(\lambda)$ satisfies `0 ≤ v`. -/
theorem IsMrscVert.fst_nonneg {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hu : IsMrscVert r s c lam u) : 0 ≤ u.1 := by
  obtain ⟨p, rfl⟩ := hu; exact mrscVertexMap_fst_nonneg r s c p.1
/-- Active vertex subtype $V(M_{r,s,c}(\lambda))$ of $M_{r,s,c}(\lambda)$. -/
abbrev MrscVert (r s c : ℕ) (lam : YoungDiagram) : Type :=
  {u : ℤ × ZMod c // IsMrscVert r s c lam u}
theorem MrscVert.fst_nonneg {r s c : ℕ} {lam : YoungDiagram} (u : MrscVert r s c lam) :
    0 ≤ u.1.1 := u.2.fst_nonneg
/-- The SE directed multigraph $M_{r,s,c}(\lambda)$ on active vertex set `lam.MrscVert r s c` and
edge set `lam.BoundaryEdge`. -/
def mrscGraph (r s c : ℕ) (lam : YoungDiagram) :
    SEMultigraph (MrscVert r s c lam) (BoundaryEdge lam) :=
  ⟨⟨fun e ↦ ⟨mrscVertexMap r s c e.srcPt, ⟨(boundaryGraph lam).src e, rfl⟩⟩,
    fun e ↦ ⟨mrscVertexMap r s c e.tgtPt, ⟨(boundaryGraph lam).tgt e, rfl⟩⟩⟩, BoundaryEdge.dir⟩
theorem mrscGraph_def (r s c : ℕ) (lam : YoungDiagram) : mrscGraph r s c lam =
    ⟨⟨fun e ↦ ⟨mrscVertexMap r s c e.srcPt, ⟨(boundaryGraph lam).src e, rfl⟩⟩,
      fun e ↦ ⟨mrscVertexMap r s c e.tgtPt, ⟨(boundaryGraph lam).tgt e, rfl⟩⟩⟩,
      BoundaryEdge.dir⟩ := rfl
@[simp, grind =] theorem mrscGraph_src_coe (r s c : ℕ) (lam : YoungDiagram) (e : BoundaryEdge lam) :
    ((mrscGraph r s c lam).src e : ℤ × ZMod c) = mrscVertexMap r s c e.srcPt := rfl
@[simp, grind =] theorem mrscGraph_tgt_coe (r s c : ℕ) (lam : YoungDiagram) (e : BoundaryEdge lam) :
    ((mrscGraph r s c lam).tgt e : ℤ × ZMod c) = mrscVertexMap r s c e.tgtPt := rfl
@[simp, grind =] theorem mrscGraph_dir (r s c : ℕ) (lam : YoungDiagram) (e : BoundaryEdge lam) :
    (mrscGraph r s c lam).dir e = e.dir := rfl
/-- The ambient-vertex SE directed multigraph $M_{r,s,c}(\lambda)$ on vertex type `ℤ × ZMod c` and
edge type `lam.BoundaryEdge`. -/
def mrscAmbientGraph (r s c : ℕ) (lam : YoungDiagram) :
    SEMultigraph (ℤ × ZMod c) (BoundaryEdge lam) :=
  ⟨⟨fun e ↦ mrscVertexMap r s c e.srcPt, fun e ↦ mrscVertexMap r s c e.tgtPt⟩, BoundaryEdge.dir⟩
theorem mrscAmbientGraph_def (r s c : ℕ) (lam : YoungDiagram) : mrscAmbientGraph r s c lam =
    ⟨⟨fun e ↦ mrscVertexMap r s c e.srcPt, fun e ↦ mrscVertexMap r s c e.tgtPt⟩,
      BoundaryEdge.dir⟩ := rfl
@[simp, grind =] theorem mrscAmbientGraph_src (r s c : ℕ) (lam : YoungDiagram)
    (e : BoundaryEdge lam) : (mrscAmbientGraph r s c lam).src e = mrscVertexMap r s c e.srcPt := rfl
@[simp, grind =] theorem mrscAmbientGraph_tgt (r s c : ℕ) (lam : YoungDiagram)
    (e : BoundaryEdge lam) : (mrscAmbientGraph r s c lam).tgt e = mrscVertexMap r s c e.tgtPt := rfl
@[simp, grind =] theorem mrscAmbientGraph_dir (r s c : ℕ) (lam : YoungDiagram)
    (e : BoundaryEdge lam) : (mrscAmbientGraph r s c lam).dir e = e.dir := rfl
/-- Canonical quotient homomorphism $q_{r,s,c} : b(\lambda) \to M_{r,s,c}(\lambda)$ of SE directed
multigraphs. -/
def mrscHom (r s c : ℕ) (lam : YoungDiagram) : (boundaryGraph lam).Hom (mrscGraph r s c lam) :=
  ⟨fun v ↦ ⟨mrscVertexMap r s c v.1, ⟨v, rfl⟩⟩, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem mrscHom_toVert_coe (r s c : ℕ) (lam : YoungDiagram)
    (v : BoundaryVert lam) : ((mrscHom r s c lam).toVert v : ℤ × ZMod c) =
      mrscVertexMap r s c v.1 := rfl
@[simp, grind =] theorem mrscHom_toEdge (r s c : ℕ) (lam : YoungDiagram) :
    (mrscHom r s c lam).toEdge = id := rfl
theorem bijective_mrscHom_toEdge (r s c : ℕ) (lam : YoungDiagram) :
    Function.Bijective (mrscHom r s c lam).toEdge := Function.bijective_id
/-- Canonical homomorphism from `lam.boundaryGraph` into `lam.mrscAmbientGraph r s c`. -/
def mrscAmbientHom (r s c : ℕ) (lam : YoungDiagram) :
    (boundaryGraph lam).Hom (mrscAmbientGraph r s c lam) :=
  ⟨fun v ↦ mrscVertexMap r s c v.1, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem mrscAmbientHom_toVert (r s c : ℕ) (lam : YoungDiagram)
    (v : BoundaryVert lam) : (mrscAmbientHom r s c lam).toVert v = mrscVertexMap r s c v.1 := rfl
@[simp, grind =] theorem mrscAmbientHom_toEdge (r s c : ℕ) (lam : YoungDiagram) :
    (mrscAmbientHom r s c lam).toEdge = id := rfl
theorem bijective_mrscAmbientHom_toEdge (r s c : ℕ) (lam : YoungDiagram) :
    Function.Bijective (mrscAmbientHom r s c lam).toEdge := Function.bijective_id
/-- The $(r,s,c)$-tour $(q_{r,s,c}(e_i))_{i \in \mathbb{Z}}$ of $M_{r,s,c}(\lambda)$. -/
noncomputable def mrscTour (r s c : ℕ) (lam : YoungDiagram) : ℤ → BoundaryEdge lam :=
  (mrscHom r s c lam).toEdge ∘ (boundaryTour lam)
theorem mrscTour_def (r s c : ℕ) (lam : YoungDiagram) :
    mrscTour r s c lam = (mrscHom r s c lam).toEdge ∘ (boundaryTour lam) := rfl
@[simp, grind =] theorem mrscTour_apply (r s c : ℕ) (lam : YoungDiagram) (i : ℤ) :
    mrscTour r s c lam i = boundaryTour lam i := rfl
/-- The $(r,s,c)$-tour `lam.mrscTour r s c` is a complete circuit of `lam.mrscGraph r s c`. -/
theorem isCompleteCircuit_mrscTour (r s c : ℕ) (lam : YoungDiagram) :
    (mrscGraph r s c lam).IsCompleteCircuit (mrscTour r s c lam) :=
  (mrscHom r s c lam).isCompleteCircuit_comp (bijective_mrscHom_toEdge r s c lam)
    (isCompleteCircuit_boundaryTour lam)
/-- The $(r,s,c)$-tour `lam.mrscTour r s c` is also a complete circuit of
`lam.mrscAmbientGraph r s c`. -/
theorem isCompleteCircuit_mrscAmbientTour (r s c : ℕ) (lam : YoungDiagram) :
    (mrscAmbientGraph r s c lam).IsCompleteCircuit (mrscTour r s c lam) :=
  (mrscAmbientHom r s c lam).isCompleteCircuit_comp (bijective_mrscAmbientHom_toEdge r s c lam)
    (isCompleteCircuit_boundaryTour lam)

theorem isBoundaryVert_iff_exists_tgtPt {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsBoundaryVert lam p ↔ ∃ e : BoundaryEdge lam, e.tgtPt = p := by
  rw [isBoundaryVert_def]; refine ⟨?_, Or.inr⟩
  rintro (⟨e, rfl⟩ | h)
  · have hcirc := (isCompleteCircuit_boundaryTour lam).2 (boundaryEdgeIndex e - 1)
    have h1 : boundaryTour lam (boundaryEdgeIndex e - 1 + 1) = e := by
      rw [sub_add_cancel, boundaryTour_boundaryEdgeIndex]
    exact ⟨boundaryTour lam (boundaryEdgeIndex e - 1),
      by simpa [h1] using congrArg Subtype.val hcirc⟩
  · exact h

theorem isBoundaryVert_iff_exists_srcPt {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsBoundaryVert lam p ↔ ∃ e : BoundaryEdge lam, e.srcPt = p := by
  rw [isBoundaryVert_def]; refine ⟨?_, Or.inl⟩
  rintro (h | ⟨e, rfl⟩)
  · exact h
  · have hcirc := (isCompleteCircuit_boundaryTour lam).2 (boundaryEdgeIndex e)
    rw [boundaryTour_boundaryEdgeIndex] at hcirc
    exact ⟨boundaryTour lam (boundaryEdgeIndex e + 1), (congrArg Subtype.val hcirc).symm⟩

theorem isMrscVert_iff_exists_tgt {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} :
    IsMrscVert r s c lam u ↔
      ∃ e : BoundaryEdge lam, (mrscAmbientGraph r s c lam).tgt e = u := by
  rw [isMrscVert_def]
  refine ⟨fun ⟨⟨p, hp⟩, hu⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨(boundaryGraph lam).tgt e, he⟩⟩
  obtain ⟨e, rfl⟩ := isBoundaryVert_iff_exists_tgtPt.mp hp; exact ⟨e, hu⟩

theorem isMrscVert_iff_exists_src {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} :
    IsMrscVert r s c lam u ↔
      ∃ e : BoundaryEdge lam, (mrscAmbientGraph r s c lam).src e = u := by
  rw [isMrscVert_def]
  refine ⟨fun ⟨⟨p, hp⟩, hu⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨(boundaryGraph lam).src e, he⟩⟩
  obtain ⟨e, rfl⟩ := isBoundaryVert_iff_exists_srcPt.mp hp; exact ⟨e, hu⟩

/-- In $M_{r,s,c}(\lambda)$, every east edge departing from `(v, i)` arrives at `(v + s, i + 1)`. -/
theorem mrscAmbientGraph_tgt_of_dir_east {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscAmbientGraph r s c lam).dir e = .east) :
    (mrscAmbientGraph r s c lam).tgt e =
      (((mrscAmbientGraph r s c lam).src e).1 + (s : ℤ),
        ((mrscAmbientGraph r s c lam).src e).2 + 1) := by
  cases e with
  | south _ _ _ => cases h
  | east x y _ => ext <;> simp <;> ring

/-- In $M_{r,s,c}(\lambda)$, every south edge departing from `(v, i)` arrives at
`(v - r, i + 1)`. -/
theorem mrscAmbientGraph_tgt_of_dir_south {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscAmbientGraph r s c lam).dir e = .south) :
    (mrscAmbientGraph r s c lam).tgt e =
      (((mrscAmbientGraph r s c lam).src e).1 - (r : ℤ),
        ((mrscAmbientGraph r s c lam).src e).2 + 1) := by
  cases e with
  | east _ _ _ => cases h
  | south x y _ => ext <;> simp <;> ring

theorem mrscAmbientGraph_src_of_dir_east {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscAmbientGraph r s c lam).dir e = .east) :
    (mrscAmbientGraph r s c lam).src e =
      (((mrscAmbientGraph r s c lam).tgt e).1 - (s : ℤ),
        ((mrscAmbientGraph r s c lam).tgt e).2 - 1) := by
  rw [mrscAmbientGraph_tgt_of_dir_east h]; ext <;> simp

theorem mrscAmbientGraph_src_of_dir_south {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscAmbientGraph r s c lam).dir e = .south) :
    (mrscAmbientGraph r s c lam).src e =
      (((mrscAmbientGraph r s c lam).tgt e).1 + (r : ℤ),
        ((mrscAmbientGraph r s c lam).tgt e).2 - 1) := by
  rw [mrscAmbientGraph_tgt_of_dir_south h]; ext <;> simp

theorem mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq {r s c : ℕ} {lam μ : YoungDiagram}
    {e₁ : BoundaryEdge lam} {e₂ : BoundaryEdge μ}
    (htgt : (mrscAmbientGraph r s c lam).tgt e₁ = (mrscAmbientGraph r s c μ).tgt e₂)
    (hdir : (mrscAmbientGraph r s c lam).dir e₁ = (mrscAmbientGraph r s c μ).dir e₂) :
    (mrscAmbientGraph r s c lam).src e₁ = (mrscAmbientGraph r s c μ).src e₂ := by
  rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e₁) with hS | hE
  · rw [mrscAmbientGraph_src_of_dir_south hS,
      mrscAmbientGraph_src_of_dir_south (hdir.symm.trans hS), htgt]
  · rw [mrscAmbientGraph_src_of_dir_east hE,
      mrscAmbientGraph_src_of_dir_east (hdir.symm.trans hE), htgt]

/-- When `0 < r + s`, an edge of $M_{r,s,c}(\lambda)$ is east iff its target weight exceeds its
source weight by `s`. -/
theorem mrscAmbientGraph_dir_eq_east_iff {r s c : ℕ} (hrs : 0 < r + s) {lam : YoungDiagram}
    (e : BoundaryEdge lam) :
    (mrscAmbientGraph r s c lam).dir e = .east ↔
      ((mrscAmbientGraph r s c lam).tgt e).1 =
        ((mrscAmbientGraph r s c lam).src e).1 + (s : ℤ) := by
  refine ⟨fun h ↦ congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_east h), fun h ↦ ?_⟩
  rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e) with hS | hE
  · have := congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_south hS); omega
  · exact hE

/-- When `0 < r + s`, an edge of $M_{r,s,c}(\lambda)$ is south iff its target weight is `r` less
than its source weight. -/
theorem mrscAmbientGraph_dir_eq_south_iff {r s c : ℕ} (hrs : 0 < r + s) {lam : YoungDiagram}
    (e : BoundaryEdge lam) :
    (mrscAmbientGraph r s c lam).dir e = .south ↔
      ((mrscAmbientGraph r s c lam).tgt e).1 =
        ((mrscAmbientGraph r s c lam).src e).1 - (r : ℤ) := by
  refine ⟨fun h ↦ congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_south h), fun h ↦ ?_⟩
  rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e) with hS | hE
  · exact hS
  · have := congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_east hE); omega

private theorem finite_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private theorem finite_int_subtype_of_bdd {P : ℤ → Prop} (A B : ℤ)
    (hb : ∀ j, P j → A ≤ j ∧ j ≤ B) : Finite {j : ℤ // P j} :=
  Finite.of_injective
    (fun x : {j : ℤ // P j} ↦ (⟨(x.1 - A).toNat, by have := hb x.1 x.2; omega⟩ :
      Fin (B - A + 1).toNat))
    fun x y h ↦ by have := hb x.1 x.2; have := hb y.1 y.2; have := Fin.mk.inj h; ext; omega

private theorem abs_sub_le_of_mrscVertexMap_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {p : ℕ × ℕ} {u : ℤ × ZMod c} (hp : mrscVertexMap r s c p = u) :
    -u.1 ≤ (p.1 : ℤ) - (p.2 : ℤ) ∧ (p.1 : ℤ) - (p.2 : ℤ) ≤ u.1 := by
  have hv : (s : ℤ) * p.1 + (r : ℤ) * p.2 = u.1 := congrArg Prod.fst hp
  have hx : (p.1 : ℤ) ≤ (s : ℤ) * p.1 := by nlinarith
  have hy : (p.2 : ℤ) ≤ (r : ℤ) * p.2 := by nlinarith
  omega

/-- For `0 < r` and `0 < s`, only finitely many boundary edges arrive at any `u : ℤ × ZMod c` in
$M_{r,s,c}(\lambda)$. -/
theorem finite_tgt_mrscAmbientGraph {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram)
    (u : ℤ × ZMod c) :
    Finite {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u} := by
  have _ : Finite {j : ℤ // -u.1 ≤ j ∧ j ≤ u.1} :=
    finite_int_subtype_of_bdd (-u.1) u.1 fun _ h ↦ h
  exact Finite.of_injective
    (fun x : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u} ↦
      (⟨boundaryEdgeIndex x.1, abs_sub_le_of_mrscVertexMap_eq hr hs x.2⟩ :
        {j : ℤ // -u.1 ≤ j ∧ j ≤ u.1}))
    fun _ _ h ↦ Subtype.ext ((bijective_boundaryEdgeIndex lam).1 (Subtype.mk.inj h))

/-- For `0 < r` and `0 < s`, only finitely many boundary edges depart from any `u : ℤ × ZMod c` in
$M_{r,s,c}(\lambda)$. -/
theorem finite_src_mrscAmbientGraph {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram)
    (u : ℤ × ZMod c) :
    Finite {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).src e = u} := by
  have _ : Finite {j : ℤ // -u.1 + 1 ≤ j ∧ j ≤ u.1 + 1} :=
    finite_int_subtype_of_bdd (-u.1 + 1) (u.1 + 1) fun _ h ↦ h
  refine Finite.of_injective
    (fun x : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).src e = u} ↦
      (⟨boundaryEdgeIndex x.1, ?_⟩ : {j : ℤ // -u.1 + 1 ≤ j ∧ j ≤ u.1 + 1}))
    fun _ _ h ↦ Subtype.ext ((bijective_boundaryEdgeIndex lam).1 (Subtype.mk.inj h))
  have hb := abs_sub_le_of_mrscVertexMap_eq hr hs x.2
  rw [boundaryEdgeIndex_def, x.1.tgtPt_sub_eq_srcPt_sub_add_one]; omega

/-- For `0 < r` and `0 < s`, the arrival index set at `u` along `lam.mrscTour r s c` is finite. -/
theorem finite_arrivalIndexSet_mrscTour {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram)
    (u : ℤ × ZMod c) :
    Finite ((mrscAmbientGraph r s c lam).arrivalIndexSet (mrscTour r s c lam) u) := by
  have _ := finite_tgt_mrscAmbientGraph hr hs lam u
  exact Finite.of_injective
    (fun i : (mrscAmbientGraph r s c lam).arrivalIndexSet (mrscTour r s c lam) u ↦
      (⟨mrscTour r s c lam i.1, i.2⟩ :
        {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u}))
    fun _ _ h ↦ Subtype.ext ((isCompleteCircuit_mrscAmbientTour r s c lam).1.1 (Subtype.mk.inj h))

/-- For `0 < r` and `0 < s`, the departure index set at `u` along `lam.mrscTour r s c` is
finite. -/
theorem finite_departureIndexSet_mrscTour {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    Finite ((mrscAmbientGraph r s c lam).departureIndexSet (mrscTour r s c lam) u) := by
  have _ := finite_src_mrscAmbientGraph hr hs lam u
  exact Finite.of_injective
    (fun i : (mrscAmbientGraph r s c lam).departureIndexSet (mrscTour r s c lam) u ↦
      (⟨mrscTour r s c lam i.1, i.2⟩ :
        {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).src e = u}))
    fun _ _ h ↦ Subtype.ext ((isCompleteCircuit_mrscAmbientTour r s c lam).1.1 (Subtype.mk.inj h))

/-- Number $\mathrm{Ein}(u)$ of east edges arriving at `u` in the $(r,s,c)$-tour of `lam`. -/
noncomputable def mrscEin (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : ℕ :=
  Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam i) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .east}
/-- Number $\mathrm{Sin}(u)$ of south edges arriving at `u` in the $(r,s,c)$-tour of `lam`. -/
noncomputable def mrscSin (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : ℕ :=
  Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam i) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .south}
/-- Number $\mathrm{Eout}(u)$ of east edges departing from `u` in the $(r,s,c)$-tour of `lam`. -/
noncomputable def mrscEout (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : ℕ :=
  Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).src (mrscTour r s c lam i) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .east}
/-- Number $\mathrm{Sout}(u)$ of south edges departing from `u` in the $(r,s,c)$-tour of `lam`. -/
noncomputable def mrscSout (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : ℕ :=
  Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).src (mrscTour r s c lam i) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .south}

theorem mrscEin_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : mrscEin r s c lam u =
    Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam i) = u ∧
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .east} := rfl
theorem mrscSin_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : mrscSin r s c lam u =
    Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam i) = u ∧
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .south} := rfl
theorem mrscEout_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : mrscEout r s c lam u =
    Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).src (mrscTour r s c lam i) = u ∧
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .east} := rfl
theorem mrscSout_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : mrscSout r s c lam u =
    Nat.card {i : ℤ // (mrscAmbientGraph r s c lam).src (mrscTour r s c lam i) = u ∧
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam i) = .south} := rfl
theorem mrscEin_eq_card_edges (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscEin r s c lam u = Nat.card {e : BoundaryEdge lam //
      (mrscAmbientGraph r s c lam).tgt e = u ∧ (mrscAmbientGraph r s c lam).dir e = .east} :=
  Nat.card_congr <| (boundaryEdgeEquivInt lam).symm.subtypeEquiv fun _ ↦ Iff.rfl
theorem mrscSin_eq_card_edges (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscSin r s c lam u = Nat.card {e : BoundaryEdge lam //
      (mrscAmbientGraph r s c lam).tgt e = u ∧ (mrscAmbientGraph r s c lam).dir e = .south} :=
  Nat.card_congr <| (boundaryEdgeEquivInt lam).symm.subtypeEquiv fun _ ↦ Iff.rfl
theorem mrscEout_eq_card_edges (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscEout r s c lam u = Nat.card {e : BoundaryEdge lam //
      (mrscAmbientGraph r s c lam).src e = u ∧ (mrscAmbientGraph r s c lam).dir e = .east} :=
  Nat.card_congr <| (boundaryEdgeEquivInt lam).symm.subtypeEquiv fun _ ↦ Iff.rfl
theorem mrscSout_eq_card_edges (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscSout r s c lam u = Nat.card {e : BoundaryEdge lam //
      (mrscAmbientGraph r s c lam).src e = u ∧ (mrscAmbientGraph r s c lam).dir e = .south} :=
  Nat.card_congr <| (boundaryEdgeEquivInt lam).symm.subtypeEquiv fun _ ↦ Iff.rfl
theorem mrscEin_eq_zero_of_neg {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : u.1 < 0) :
    mrscEin r s c lam u = 0 := Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨i, htgt, _⟩ ↦ by
  have hnn := mrscVertexMap_fst_nonneg r s c (mrscTour r s c lam i).tgtPt
  rw [← mrscAmbientGraph_tgt, htgt] at hnn; omega⟩
theorem mrscSin_eq_zero_of_neg {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : u.1 < 0) :
    mrscSin r s c lam u = 0 := Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨i, htgt, _⟩ ↦ by
  have hnn := mrscVertexMap_fst_nonneg r s c (mrscTour r s c lam i).tgtPt
  rw [← mrscAmbientGraph_tgt, htgt] at hnn; omega⟩
theorem mrscEout_eq_zero_of_neg {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : u.1 < 0) :
    mrscEout r s c lam u = 0 := Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨i, hsrc, _⟩ ↦ by
  have hnn := mrscVertexMap_fst_nonneg r s c (mrscTour r s c lam i).srcPt
  rw [← mrscAmbientGraph_src, hsrc] at hnn; omega⟩
theorem mrscSout_eq_zero_of_neg {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : u.1 < 0) :
    mrscSout r s c lam u = 0 := Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨i, hsrc, _⟩ ↦ by
  have hnn := mrscVertexMap_fst_nonneg r s c (mrscTour r s c lam i).srcPt
  rw [← mrscAmbientGraph_src, hsrc] at hnn; omega⟩

/-- East edges arriving at `(v + s, i + 1)` correspond bijectively to east edges departing from
`(v, i)`. -/
@[simp, grind =] theorem mrscEin_add_east (r s c : ℕ) (lam : YoungDiagram) (v : ℤ) (i : ZMod c) :
    mrscEin r s c lam (v + (s : ℤ), i + 1) = mrscEout r s c lam (v, i) := by
  rw [mrscEin_eq_card_edges, mrscEout_eq_card_edges]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ and_congr_left fun hE ↦ ?_)
  rw [mrscAmbientGraph_tgt_of_dir_east hE, Prod.mk.injEq, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, add_right_cancel h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, congrArg (· + 1) h2⟩⟩

/-- South edges arriving at `(v - r, i + 1)` correspond bijectively to south edges departing from
`(v, i)`. -/
@[simp, grind =] theorem mrscSin_sub_south (r s c : ℕ) (lam : YoungDiagram) (v : ℤ) (i : ZMod c) :
    mrscSin r s c lam (v - (r : ℤ), i + 1) = mrscSout r s c lam (v, i) := by
  rw [mrscSin_eq_card_edges, mrscSout_eq_card_edges]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ and_congr_left fun hS ↦ ?_)
  rw [mrscAmbientGraph_tgt_of_dir_south hS, Prod.mk.injEq, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, add_right_cancel h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, congrArg (· + 1) h2⟩⟩

private def splitSEDirSubtype {α : Type*} (P : α → Prop) (d : α → SEDir) :
    {a : α // P a} ≃ {a : α // P a ∧ d a = .east} ⊕ {a : α // P a ∧ d a = .south} where
  toFun x := if h : d x.1 = .east then Sum.inl ⟨x.1, x.2, h⟩
    else Sum.inr ⟨x.1, x.2, SEDir.ne_east_iff.mp h⟩
  invFun | Sum.inl x => ⟨x.1, x.2.1⟩ | Sum.inr x => ⟨x.1, x.2.1⟩
  left_inv _ := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨_, _, hd⟩ => by dsimp only; rw [dite_eq_left hd]
    | Sum.inr ⟨_, _, hd⟩ => by dsimp only; rw [dite_eq_right (SEDir.ne_east_iff.mpr hd)]

private theorem natCard_eq_add_of_dir {α : Type*} (P : α → Prop) (d : α → SEDir)
    [Finite {a : α // P a}] :
    Nat.card {a : α // P a} =
      Nat.card {a : α // P a ∧ d a = .east} + Nat.card {a : α // P a ∧ d a = .south} := by
  classical
  have _ : Finite {a : α // P a ∧ d a = .east} := finite_of_imp fun _ h ↦ h.1
  have _ : Finite {a : α // P a ∧ d a = .south} := finite_of_imp fun _ h ↦ h.1
  let _ := Fintype.ofFinite {a : α // P a ∧ d a = .east}
  let _ := Fintype.ofFinite {a : α // P a ∧ d a = .south}
  rw [Nat.card_congr (splitSEDirSubtype P d), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- Flow conservation at every vertex `u : ℤ × ZMod c` of $M_{r,s,c}(\lambda)$ when `0 < r` and
`0 < s`: $\mathrm{Ein}(u) + \mathrm{Sin}(u) = \mathrm{Eout}(u) + \mathrm{Sout}(u)$. -/
theorem mrscEin_add_mrscSin_eq_mrscEout_add_mrscSout {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscEin r s c lam u + mrscSin r s c lam u =
      mrscEout r s c lam u + mrscSout r s c lam u := by
  have _ := finite_arrivalIndexSet_mrscTour hr hs lam u
  have _ := finite_departureIndexSet_mrscTour hr hs lam u
  rw [mrscEin_def, mrscSin_def, ← natCard_eq_add_of_dir,
    mrscEout_def, mrscSout_def, ← natCard_eq_add_of_dir]
  exact Nat.card_congr <| (Equiv.addRight (1 : ℤ)).subtypeEquiv fun j ↦ by
    dsimp only [Equiv.coe_addRight]
    rw [← (isCompleteCircuit_mrscAmbientTour r s c lam).2 j]

/-- Equality $M_{r,s,c}(\lambda) = M_{r,s,c}(\mu)$ of $(r,s,c)$-multigraphs as a label- and
direction-preserving bijection between their edge sets. -/
def SameMrscGraph (r s c : ℕ) (lam μ : YoungDiagram) : Prop :=
  ∃ φ : BoundaryEdge lam ≃ BoundaryEdge μ, ∀ e,
    (mrscAmbientGraph r s c μ).src (φ e) = (mrscAmbientGraph r s c lam).src e ∧
      (mrscAmbientGraph r s c μ).tgt (φ e) = (mrscAmbientGraph r s c lam).tgt e ∧
      (mrscAmbientGraph r s c μ).dir (φ e) = (mrscAmbientGraph r s c lam).dir e
theorem sameMrscGraph_def (r s c : ℕ) (lam μ : YoungDiagram) :
    SameMrscGraph r s c lam μ ↔
      ∃ φ : BoundaryEdge lam ≃ BoundaryEdge μ, ∀ e,
        (mrscAmbientGraph r s c μ).src (φ e) = (mrscAmbientGraph r s c lam).src e ∧
          (mrscAmbientGraph r s c μ).tgt (φ e) = (mrscAmbientGraph r s c lam).tgt e ∧
          (mrscAmbientGraph r s c μ).dir (φ e) = (mrscAmbientGraph r s c lam).dir e := Iff.rfl

@[refl] theorem SameMrscGraph.refl (r s c : ℕ) (lam : YoungDiagram) : SameMrscGraph r s c lam lam :=
  ⟨Equiv.refl _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
theorem SameMrscGraph.symm {r s c : ℕ} {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) :
    SameMrscGraph r s c μ lam := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun e ↦ ?_⟩
  have he := hφ (φ.symm e); rw [φ.apply_symm_apply] at he
  exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
theorem SameMrscGraph.trans {r s c : ℕ} {lam μ ν : YoungDiagram}
    (h₁ : SameMrscGraph r s c lam μ) (h₂ : SameMrscGraph r s c μ ν) :
    SameMrscGraph r s c lam ν := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂; refine ⟨φ₁.trans φ₂, fun e ↦ ?_⟩
  exact ⟨(hφ₂ (φ₁ e)).1.trans (hφ₁ e).1, (hφ₂ (φ₁ e)).2.1.trans (hφ₁ e).2.1,
    (hφ₂ (φ₁ e)).2.2.trans (hφ₁ e).2.2⟩
/-- Isomorphic $(r,s,c)$-multigraphs have identical sets of active vertices. -/
theorem SameMrscGraph.isMrscVert_eq {r s c : ℕ} {lam μ : YoungDiagram}
    (h : SameMrscGraph r s c lam μ) : IsMrscVert r s c lam = IsMrscVert r s c μ := by
  obtain ⟨φ, hφ⟩ := h; ext u; rw [isMrscVert_iff_exists_tgt, isMrscVert_iff_exists_tgt]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨φ e, (hφ e).2.1.trans he⟩,
    fun ⟨e', he'⟩ ↦ ⟨φ.symm e', by rw [← (hφ (φ.symm e')).2.1, φ.apply_symm_apply, he']⟩⟩
theorem SameMrscGraph.mrscEin_eq {r s c : ℕ} {lam μ : YoungDiagram}
    (h : SameMrscGraph r s c lam μ) (u : ℤ × ZMod c) :
    mrscEin r s c lam u = mrscEin r s c μ u := by
  obtain ⟨φ, hφ⟩ := h; rw [mrscEin_eq_card_edges, mrscEin_eq_card_edges]
  exact Nat.card_congr <| φ.subtypeEquiv fun e ↦ by rw [(hφ e).2.1, (hφ e).2.2]
theorem SameMrscGraph.mrscSin_eq {r s c : ℕ} {lam μ : YoungDiagram}
    (h : SameMrscGraph r s c lam μ) (u : ℤ × ZMod c) :
    mrscSin r s c lam u = mrscSin r s c μ u := by
  obtain ⟨φ, hφ⟩ := h; rw [mrscSin_eq_card_edges, mrscSin_eq_card_edges]
  exact Nat.card_congr <| φ.subtypeEquiv fun e ↦ by rw [(hφ e).2.1, (hφ e).2.2]
theorem SameMrscGraph.mrscEout_eq {r s c : ℕ} {lam μ : YoungDiagram}
    (h : SameMrscGraph r s c lam μ) (u : ℤ × ZMod c) :
    mrscEout r s c lam u = mrscEout r s c μ u := by
  obtain ⟨φ, hφ⟩ := h; rw [mrscEout_eq_card_edges, mrscEout_eq_card_edges]
  exact Nat.card_congr <| φ.subtypeEquiv fun e ↦ by rw [(hφ e).1, (hφ e).2.2]
theorem SameMrscGraph.mrscSout_eq {r s c : ℕ} {lam μ : YoungDiagram}
    (h : SameMrscGraph r s c lam μ) (u : ℤ × ZMod c) :
    mrscSout r s c lam u = mrscSout r s c μ u := by
  obtain ⟨φ, hφ⟩ := h; rw [mrscSout_eq_card_edges, mrscSout_eq_card_edges]
  exact Nat.card_congr <| φ.subtypeEquiv fun e ↦ by rw [(hφ e).1, (hφ e).2.2]
private def boundaryEdgeSigmaEquiv (r s c : ℕ) (ν : YoungDiagram) :
    BoundaryEdge ν ≃ (ud : (ℤ × ZMod c) × SEDir) ×
      {e : BoundaryEdge ν // (mrscAmbientGraph r s c ν).tgt e = ud.1 ∧
        (mrscAmbientGraph r s c ν).dir e = ud.2} :=
  ⟨fun e ↦ ⟨((mrscAmbientGraph r s c ν).tgt e, (mrscAmbientGraph r s c ν).dir e), ⟨e, rfl, rfl⟩⟩,
    fun x ↦ x.2.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, rfl, rfl⟩⟩ ↦ rfl⟩
/-- For `0 < r` and `0 < s`, `SameMrscGraph r s c lam μ` holds iff `lam` and `μ` have equal
incoming east and south edge multiplicities at every `u : ℤ × ZMod c`. -/
theorem sameMrscGraph_iff_mrscEin_mrscSin {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {c : ℕ}
    {lam μ : YoungDiagram} :
    SameMrscGraph r s c lam μ ↔
      ∀ u : ℤ × ZMod c,
        mrscEin r s c lam u = mrscEin r s c μ u ∧ mrscSin r s c lam u = mrscSin r s c μ u := by
  refine ⟨fun h u ↦ ⟨h.mrscEin_eq u, h.mrscSin_eq u⟩, fun h ↦ ?_⟩
  classical
  have hfib : ∀ ud : (ℤ × ZMod c) × SEDir,
      Nonempty ({e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = ud.1 ∧
          (mrscAmbientGraph r s c lam).dir e = ud.2} ≃
        {e : BoundaryEdge μ // (mrscAmbientGraph r s c μ).tgt e = ud.1 ∧
          (mrscAmbientGraph r s c μ).dir e = ud.2}) := fun ⟨u, d⟩ ↦ by
    have _ := finite_tgt_mrscAmbientGraph hr hs lam u
    have _ := finite_tgt_mrscAmbientGraph hr hs μ u
    have _ : Finite {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u ∧
        (mrscAmbientGraph r s c lam).dir e = d} := finite_of_imp fun _ hh ↦ hh.1
    have _ : Finite {e : BoundaryEdge μ // (mrscAmbientGraph r s c μ).tgt e = u ∧
        (mrscAmbientGraph r s c μ).dir e = d} := finite_of_imp fun _ hh ↦ hh.1
    let _ := Fintype.ofFinite {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u ∧
      (mrscAmbientGraph r s c lam).dir e = d}
    let _ := Fintype.ofFinite {e : BoundaryEdge μ // (mrscAmbientGraph r s c μ).tgt e = u ∧
      (mrscAmbientGraph r s c μ).dir e = d}
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    cases d
    · simpa [mrscSin_eq_card_edges] using (h u).2
    · simpa [mrscEin_eq_card_edges] using (h u).1
  let ψ := Equiv.sigmaCongrRight fun ud ↦ (hfib ud).some
  let φ := ((boundaryEdgeSigmaEquiv r s c lam).trans ψ).trans (boundaryEdgeSigmaEquiv r s c μ).symm
  refine ⟨φ, fun e ↦ ?_⟩
  have htd : (mrscAmbientGraph r s c μ).tgt (φ e) = (mrscAmbientGraph r s c lam).tgt e ∧
      (mrscAmbientGraph r s c μ).dir (φ e) = (mrscAmbientGraph r s c lam).dir e :=
    ((hfib ((mrscAmbientGraph r s c lam).tgt e, (mrscAmbientGraph r s c lam).dir e)).some
      ⟨e, rfl, rfl⟩).2
  exact ⟨mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq htd.1 htd.2, htd.1, htd.2⟩

/-- For `0 < r` and `0 < s`, `SameMrscGraph r s c lam μ` holds iff `lam` and `μ` have equal
outgoing east and south edge multiplicities at every `u : ℤ × ZMod c`. -/
theorem sameMrscGraph_iff_mrscEout_mrscSout {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {c : ℕ}
    {lam μ : YoungDiagram} :
    SameMrscGraph r s c lam μ ↔
      ∀ u : ℤ × ZMod c,
        mrscEout r s c lam u = mrscEout r s c μ u ∧ mrscSout r s c lam u = mrscSout r s c μ u := by
  rw [sameMrscGraph_iff_mrscEin_mrscSin hr hs]
  refine ⟨fun h ⟨v, i⟩ ↦ ⟨by simpa using (h (v + (s : ℤ), i + 1)).1,
      by simpa using (h (v - (r : ℤ), i + 1)).2⟩, fun h ⟨v, i⟩ ↦ ⟨?_, ?_⟩⟩
  · have hE := (h (v - (s : ℤ), i - 1)).1
    rw [← mrscEin_add_east, ← mrscEin_add_east, sub_add_cancel, sub_add_cancel] at hE; exact hE
  · have hS := (h (v + (r : ℤ), i - 1)).2
    rw [← mrscSin_sub_south, ← mrscSin_sub_south, add_sub_cancel_right, sub_add_cancel] at hS
    exact hS

/-! ### 2. Cylindrical strip uniqueness and determination of the $c$-core -/

private theorem lattice_point_mrsc_iff_shift {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) {v : ℤ} {i : ZMod c} {p₀ p : ℤ × ℤ}
    (hp₀ : (s : ℤ) * p₀.1 + (r : ℤ) * p₀.2 = v ∧ ((p₀.1 - p₀.2 : ℤ) : ZMod c) = i) :
    ((s : ℤ) * p.1 + (r : ℤ) * p.2 = v ∧ ((p.1 - p.2 : ℤ) : ZMod c) = i) ↔
      ∃ k : ℤ,
        p.1 = p₀.1 + k * ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (r : ℤ) ∧
          p.2 = p₀.2 - k * ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (s : ℤ) := by
  set L : ℕ := Nat.lcm c (r + s)
  set d : ℕ := L / (r + s)
  have hd_mul : d * (r + s) = L := Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  have hc_dvd_L : (c : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_lcm_left c (r + s))
  refine ⟨fun ⟨hv, hi⟩ ↦ ?_, fun ⟨k, hx, hy⟩ ↦ ?_⟩
  · have hlin : (s : ℤ) * (p.1 - p₀.1) = (r : ℤ) * (p₀.2 - p.2) := by linarith [hp₀.1, hv]
    have hnat : r ∣ s * (p.1 - p₀.1).natAbs :=
      ⟨(p₀.2 - p.2).natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hlin⟩
    obtain ⟨a, ha⟩ : (r : ℤ) ∣ p.1 - p₀.1 :=
      Int.ofNat_dvd_left.mpr (hrs.dvd_of_dvd_mul_left hnat)
    have hy_eq : p₀.2 - p.2 = (s : ℤ) * a :=
      mul_left_cancel₀ (by positivity : (r : ℤ) ≠ 0) <|
        by rw [← hlin, ha]; ring
    have hdiff : (p.1 - p.2) - (p₀.1 - p₀.2) = a * ((r + s : ℕ) : ℤ) := by push_cast; linarith
    have hcdvd : (c : ℤ) ∣ a * ((r + s : ℕ) : ℤ) := by
      rw [← hdiff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hi, hp₀.2, sub_self])
    have hLdvd : (L : ℤ) ∣ a * ((r + s : ℕ) : ℤ) := by
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hcdvd ⊢
      refine Nat.lcm_dvd hcdvd ?_
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]; exact dvd_mul_left _ _
    obtain ⟨k, rfl⟩ : (d : ℤ) ∣ a :=
      (mul_dvd_mul_iff_right (by positivity : ((r + s : ℕ) : ℤ) ≠ 0)).mp
        (by rwa [← Nat.cast_mul, hd_mul])
    exact ⟨k, by linarith, by linarith⟩
  · refine ⟨by rw [hx, hy]; linarith [hp₀.1], ?_⟩
    have hd_int : (d : ℤ) * ((r + s : ℕ) : ℤ) = (L : ℤ) := by exact_mod_cast hd_mul
    have hsub : p.1 - p.2 = (p₀.1 - p₀.2) + k * (L : ℤ) := by
      rw [hx, hy]
      calc
        p₀.1 + k * (d : ℤ) * (r : ℤ) - (p₀.2 - k * (d : ℤ) * (s : ℤ))
            = (p₀.1 - p₀.2) + k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by ring
        _ = (p₀.1 - p₀.2) + k * (L : ℤ) := by rw [← Nat.cast_add, hd_int]
    obtain ⟨q, hq⟩ := hc_dvd_L
    rw [hsub, Int.cast_add, Int.cast_mul, hq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, add_zero, hp₀.2]

/-- If some lattice point $(x, y) \in \mathbb{Z}^2$ satisfies $s x + r y = v$ and
$x - y \equiv i \pmod{c}$, then for every real number `m` there is a unique such lattice point in
the strip $m \le x - y < m + \mathrm{lcm}(c, r + s)$. -/
theorem existsUnique_lattice_point_mrsc_strip_real {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) {v : ℤ} {i : ZMod c}
    (hex : ∃ p : ℤ × ℤ, (s : ℤ) * p.1 + (r : ℤ) * p.2 = v ∧ ((p.1 - p.2 : ℤ) : ZMod c) = i)
    (m : ℝ) :
    ∃! p : ℤ × ℤ,
      (s : ℤ) * p.1 + (r : ℤ) * p.2 = v ∧ ((p.1 - p.2 : ℤ) : ZMod c) = i ∧
        m ≤ (p.1 : ℝ) - (p.2 : ℝ) ∧ (p.1 : ℝ) - (p.2 : ℝ) < m + (Nat.lcm c (r + s) : ℝ) := by
  obtain ⟨p₀, hp₀⟩ := hex
  set L : ℕ := Nat.lcm c (r + s)
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
  set d : ℕ := L / (r + s)
  have hd_mul : d * (r + s) = L := Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  set α : ℝ := (m - ((p₀.1 : ℝ) - (p₀.2 : ℝ))) / (L : ℝ)
  set k₀ : ℤ := ⌈α⌉
  let p₁ : ℤ × ℤ := (p₀.1 + k₀ * (d : ℤ) * (r : ℤ), p₀.2 - k₀ * (d : ℤ) * (s : ℤ))
  have hdiff_k : ∀ k : ℤ,
      ((p₀.1 + k * (d : ℤ) * (r : ℤ) : ℤ) : ℝ) - ((p₀.2 - k * (d : ℤ) * (s : ℤ) : ℤ) : ℝ) =
        ((p₀.1 : ℝ) - (p₀.2 : ℝ)) + (k : ℝ) * (L : ℝ) := fun k ↦ by
    have hd_real : (d : ℝ) * ((r : ℝ) + (s : ℝ)) = (L : ℝ) := by exact_mod_cast hd_mul
    push_cast
    calc
      (p₀.1 : ℝ) + (k : ℝ) * (d : ℝ) * (r : ℝ) - ((p₀.2 : ℝ) - (k : ℝ) * (d : ℝ) * (s : ℝ))
          = ((p₀.1 : ℝ) - (p₀.2 : ℝ)) + (k : ℝ) * ((d : ℝ) * ((r : ℝ) + (s : ℝ))) := by ring
      _ = ((p₀.1 : ℝ) - (p₀.2 : ℝ)) + (k : ℝ) * (L : ℝ) := by rw [hd_real]
  have hp₁_eq := (lattice_point_mrsc_iff_shift hr hs hrs hp₀ (p := p₁)).mpr ⟨k₀, rfl, rfl⟩
  have hαL : α * (L : ℝ) = m - ((p₀.1 : ℝ) - (p₀.2 : ℝ)) := div_mul_cancel₀ _ hL_real.ne'
  refine ⟨p₁, ⟨hp₁_eq.1, hp₁_eq.2, ?_, ?_⟩, fun p ⟨hpv, hpi, hlo, hhi⟩ ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_right (Int.le_ceil α) hL_real.le; linarith [hdiff_k k₀]
  · have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one α) hL_real; linarith [hdiff_k k₀]
  · obtain ⟨k, hkx, hky⟩ := (lattice_point_mrsc_iff_shift hr hs hrs hp₀).mp ⟨hpv, hpi⟩
    have hp_diff : (p.1 : ℝ) - (p.2 : ℝ) = ((p₀.1 : ℝ) - (p₀.2 : ℝ)) + (k : ℝ) * (L : ℝ) := by
      rw [hkx, hky]; exact hdiff_k k
    have hk_ge : α ≤ (k : ℝ) := by rw [div_le_iff₀ hL_real]; linarith [hp_diff]
    have hk_lt : (k : ℝ) < α + 1 :=
      lt_of_mul_lt_mul_right (by linarith [hp_diff] : (k : ℝ) * (L : ℝ) < (α + 1) * (L : ℝ))
        hL_real.le
    have hk0_le : k₀ ≤ k := Int.ceil_le.mpr hk_ge
    have hk_lt_succ : k < k₀ + 1 :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [Int.le_ceil α])
    have hk_eq : k = k₀ := by omega
    subst hk_eq; exact Prod.ext hkx hky

/-- Integer-strip specialization of `existsUnique_lattice_point_mrsc_strip_real` for `m : ℤ`. -/
theorem existsUnique_lattice_point_mrsc_strip_int {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) {v : ℤ} {i : ZMod c}
    (hex : ∃ p : ℤ × ℤ, (s : ℤ) * p.1 + (r : ℤ) * p.2 = v ∧ ((p.1 - p.2 : ℤ) : ZMod c) = i)
    (m : ℤ) :
    ∃! p : ℤ × ℤ,
      (s : ℤ) * p.1 + (r : ℤ) * p.2 = v ∧ ((p.1 - p.2 : ℤ) : ZMod c) = i ∧
        m ≤ p.1 - p.2 ∧ p.1 - p.2 < m + (Nat.lcm c (r + s) : ℤ) := by
  have hreal := existsUnique_lattice_point_mrsc_strip_real hr hs hc hrs hex (m : ℝ)
  have hiff : ∀ p : ℤ × ℤ,
      (m ≤ p.1 - p.2 ∧ p.1 - p.2 < m + (Nat.lcm c (r + s) : ℤ)) ↔
        ((m : ℝ) ≤ (p.1 : ℝ) - (p.2 : ℝ) ∧
          (p.1 : ℝ) - (p.2 : ℝ) < (m : ℝ) + (Nat.lcm c (r + s) : ℝ)) := fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  obtain ⟨p₁, ⟨hv₁, hi₁, hlo₁, hhi₁⟩, huniq⟩ := hreal
  exact ⟨p₁, ⟨hv₁, hi₁, (hiff p₁).mpr ⟨hlo₁, hhi₁⟩⟩,
    fun p ⟨hvp, hip, hlop, hhip⟩ ↦ huniq p ⟨hvp, hip, ((hiff p).mp ⟨hlop, hhip⟩).1,
      ((hiff p).mp ⟨hlop, hhip⟩).2⟩⟩

private theorem boundarySeq_eq_east_of_rowLen_zero_lt {ν : YoungDiagram} {j : ℤ}
    (hj : (ν.rowLen 0 : ℤ) < j) : boundarySeq ν j = .east := by
  rw [boundarySeq_eq_east_iff]; rintro ⟨y, rfl⟩
  rw [intBetaNumber_apply] at hj; have := ν.rowLen_anti 0 y (Nat.zero_le y); omega

private theorem east_tgt_fst_le_iff_le {r s c : ℕ} (hs : 0 < s) {ν : YoungDiagram} {m : ℕ}
    (hm_wt : s * ν.rowLen 0 + r * ν.colLen 0 ≤ s * m) {j : ℤ} (hE : boundarySeq ν j = .east) :
    j ≤ (m : ℤ) ↔
      ((mrscAmbientGraph r s c ν).tgt (boundaryTour ν j)).1 ≤ (s : ℤ) * (m : ℤ) := by
  have hj_idx : boundaryEdgeIndex (boundaryTour ν j) = j := boundaryEdgeIndex_boundaryTour ν j
  have hdir : (boundaryTour ν j).dir = .east := hE
  cases he : boundaryTour ν j with
  | south _ _ _ => rw [he] at hdir; cases hdir
  | east x y h =>
    have hy : y = ν.colLen x := isBoundaryEastStep_iff.mp h
    rw [he, boundaryEdgeIndex_east] at hj_idx
    simp only [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_east, mrscVertexMap_apply, Nat.cast_add,
      Nat.cast_one]
    have hw_eq : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * (y : ℤ) =
        (s : ℤ) * j + ((s : ℤ) + (r : ℤ)) * (y : ℤ) := by rw [← hj_idx]; ring
    refine ⟨fun hj_le ↦ ?_, fun hw_le ↦ ?_⟩
    · rcases lt_or_ge x (ν.rowLen 0) with hx_lt | hx_ge
      · have hy_le : y ≤ ν.colLen 0 := hy ▸ ν.colLen_anti 0 x (Nat.zero_le x)
        exact_mod_cast
          (Nat.add_le_add (Nat.mul_le_mul_left s hx_lt) (Nat.mul_le_mul_left r hy_le)).trans hm_wt
      · have hy0 : y = 0 := hy ▸ Nat.eq_zero_of_not_pos fun hc ↦
          (not_lt.mpr hx_ge) (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc))
        rw [hw_eq, hy0, Nat.cast_zero, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hj_le (by positivity)
    · have : 0 ≤ ((s : ℤ) + (r : ℤ)) * (y : ℤ) := by positivity
      exact le_of_mul_le_mul_left (by linarith [hw_eq] : (s : ℤ) * j ≤ (s : ℤ) * (m : ℤ))
        (by positivity)

/-- For `0 < r`, `0 < s`, and `s * ν.rowLen 0 + r * ν.colLen 0 ≤ s * m`, the number of east steps
in `ν.boundarySeq` at indices `j ≤ m` in residue class `i : ZMod c` equals
$\sum_{w = 0}^{s m} \mathrm{Ein}(w, i)$. -/
theorem card_east_le_eq_sum_mrscEin {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (ν : YoungDiagram) {m : ℕ} (hm_wt : s * ν.rowLen 0 + r * ν.colLen 0 ≤ s * m) (i : ZMod c) :
    Nat.card {j : ℤ // boundarySeq ν j = .east ∧ j ≤ (m : ℤ) ∧ (j : ZMod c) = i} =
      ∑ w ∈ Finset.range (s * m + 1), mrscEin r s c ν ((w : ℤ), i) := by
  classical
  have _ := (isEventuallySE_boundarySeq ν).finite_east_le (m : ℤ)
  have _ : Finite {j : ℤ // boundarySeq ν j = .east ∧ j ≤ (m : ℤ) ∧ (j : ZMod c) = i} :=
    finite_of_imp (P := fun j : ℤ ↦ boundarySeq ν j = .east ∧ j ≤ (m : ℤ)) fun _ h ↦ ⟨h.1, h.2.1⟩
  let _ := Fintype.ofFinite {j : ℤ // boundarySeq ν j = .east ∧ j ≤ (m : ℤ) ∧ (j : ZMod c) = i}
  have _ : ∀ w : ℕ,
      Finite {j : ℤ // (mrscAmbientGraph r s c ν).tgt (mrscTour r s c ν j) = ((w : ℤ), i) ∧
        (mrscAmbientGraph r s c ν).dir (mrscTour r s c ν j) = .east} := fun w ↦ by
    have _ := finite_arrivalIndexSet_mrscTour hr hs ν ((w : ℤ), i)
    exact finite_of_imp
      (P := fun j : ℤ ↦ (mrscAmbientGraph r s c ν).tgt (mrscTour r s c ν j) = ((w : ℤ), i))
      fun _ h ↦ h.1
  let _ : ∀ w : ℕ, Fintype {j : ℤ //
      (mrscAmbientGraph r s c ν).tgt (mrscTour r s c ν j) = ((w : ℤ), i) ∧
        (mrscAmbientGraph r s c ν).dir (mrscTour r s c ν j) = .east} :=
    fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fin.sum_univ_eq_sum_range,
    show (∑ w : Fin (s * m + 1), mrscEin r s c ν ((w.1 : ℤ), i)) =
      Fintype.card ((w : Fin (s * m + 1)) ×
        {j : ℤ // (mrscAmbientGraph r s c ν).tgt (mrscTour r s c ν j) = ((w.1 : ℤ), i) ∧
          (mrscAmbientGraph r s c ν).dir (mrscTour r s c ν j) = .east}) by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [mrscEin_def, Nat.card_eq_fintype_card]]
  refine Fintype.card_congr
    { toFun := fun ⟨j, hE, hj_le, hj_mod⟩ ↦
        let w := ((mrscAmbientGraph r s c ν).tgt (boundaryTour ν j)).1
        have hw_lo : 0 ≤ w := mrscVertexMap_fst_nonneg r s c (boundaryTour ν j).tgtPt
        have hw_hi : w ≤ (s : ℤ) * (m : ℤ) := (east_tgt_fst_le_iff_le hs hm_wt hE).mp hj_le
        have htgt2 : ((mrscAmbientGraph r s c ν).tgt (boundaryTour ν j)).2 = i := by
          simpa [mrscAmbientGraph_tgt, ← boundaryEdgeIndex_def,
            boundaryEdgeIndex_boundaryTour ν j] using hj_mod
        ⟨⟨w.toNat, by omega⟩, ⟨j, Prod.ext (Int.toNat_of_nonneg hw_lo).symm htgt2, hE⟩⟩
      invFun := fun ⟨w, ⟨j, htgt, hdir⟩⟩ ↦
        have hE : boundarySeq ν j = .east := hdir
        have hw_hi : ((mrscAmbientGraph r s c ν).tgt (boundaryTour ν j)).1 ≤ (s : ℤ) * (m : ℤ) := by
          have hw' := w.2
          have hf := congrArg Prod.fst htgt
          dsimp only [mrscTour_apply] at hf; omega
        have hj_mod : (j : ZMod c) = i := by
          simpa [mrscTour_apply, mrscAmbientGraph_tgt, ← boundaryEdgeIndex_def,
            boundaryEdgeIndex_boundaryTour ν j] using congrArg Prod.snd htgt
        ⟨j, hE, (east_tgt_fst_le_iff_le hs hm_wt hE).mpr hw_hi, hj_mod⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨w, ⟨j, htgt, _⟩⟩ ↦ by
        have hw_eq : ((mrscAmbientGraph r s c ν).tgt (boundaryTour ν j)).1 = (w.1 : ℤ) :=
          congrArg Prod.fst htgt
        ext <;> dsimp only; omega }

/-- If `0 < r`, `0 < s`, `0 < c`, and $M_{r,s,c}(\lambda) = M_{r,s,c}(\mu)$, then `lam` and `μ` have
the same $c$-core. -/
theorem SameMrscGraph.cCore_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) :
    cCore c lam = cCore c μ := by
  let B : ℕ := max (lam.rowLen 0 + r * lam.colLen 0) (μ.rowLen 0 + r * μ.colLen 0) + 1
  let m : ℕ := c * B
  have hB_le_m : B ≤ m := Nat.le_mul_of_pos_left B hc
  have hm_wt : ∀ ν : YoungDiagram, ν.rowLen 0 + r * ν.colLen 0 ≤ m →
      s * ν.rowLen 0 + r * ν.colLen 0 ≤ s * m := fun ν hle ↦
    calc
      s * ν.rowLen 0 + r * ν.colLen 0
          ≤ s * ν.rowLen 0 + s * (r * ν.colLen 0) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hs) _
      _ = s * (ν.rowLen 0 + r * ν.colLen 0) := (Nat.mul_add _ _ _).symm
      _ ≤ s * m := Nat.mul_le_mul_left s hle
  have hL : lam.rowLen 0 + r * lam.colLen 0 < B := Nat.lt_succ_of_le (le_max_left _ _)
  have hR : μ.rowLen 0 + r * μ.colLen 0 < B := Nat.lt_succ_of_le (le_max_right _ _)
  refine cCore_eq_of_card_east_le_eq_of_eq_gt hc (m := (m : ℤ)) ⟨(B : ℤ), Nat.cast_mul c B⟩
    (fun _ j hj _ ↦ ?_) (fun i ↦ ?_)
  · rw [boundarySeq_eq_east_of_rowLen_zero_lt (by omega),
      boundarySeq_eq_east_of_rowLen_zero_lt (by omega)]
  · rw [card_east_le_eq_sum_mrscEin hr hs c lam (hm_wt lam (hL.le.trans hB_le_m)) i,
      card_east_le_eq_sum_mrscEin hr hs c μ (hm_wt μ (hR.le.trans hB_le_m)) i]
    exact Finset.sum_congr rfl fun w _ ↦ h.mrscEin_eq ((w : ℤ), i)

end Papers.arxiv_2208_09310
end
