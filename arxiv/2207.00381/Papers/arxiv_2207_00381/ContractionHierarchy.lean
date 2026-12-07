module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Werner, Tim Zeitz, "Combining
   Predicted and Live Traffic with Time-Dependent A* Potentials", arXiv:2207.00381,
   https://arxiv.org/abs/2207.00381, DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2207_00381.Potentials
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Contraction Hierarchies, Lazy RPHAST, AILR, and Perfect Customization

This module formalizes Contraction Hierarchies / Customizable Contraction Hierarchies
(Section 2.2, `main.tex:287-303`), Algorithm 1 Lazy RPHAST (`main.tex:305-335`), Arrival
Interval Lazy RPHAST (Section 3.2, `main.tex:443-448`), and Perfect Customization edge
removal (Appendix C.1, `main.tex:962-992`) of Werner and Zeitz (`arXiv:2207.00381`):

* `CCHTopology G`: augmented graph $G^+ = (V, E^+)$, injective vertex importance rank
  `rank : V → ℕ`, containment $G \le G^+$, and lower-triangle shortcut closure; induced
  upward graph `upGraph` ($G^\uparrow$), downward graph `downGraph` ($G^\downarrow$), and
  reversed downward graph `revDownGraph` ($\overleftarrow{G^\downarrow}$), with acyclicity
  (`upGraph_acyclic`, `revDownGraph_acyclic`).
* `HasLowerInternal`, `tdDistLower` ($\mathcal{D}^\prec_w(u, v, \tau)$), `staticDistLower`
  ($\mathcal{D}^\prec_w(u, v)$), `ShortcutRefines`, and the **Valley-Elimination Up-Down
  Decomposition Theorem** (`exists_upDown_shortcutRefines`), yielding exact static CH/CCH
  up-down distances (`upDownDist_eq_staticDist`) and CH-Potentials feasibility.
* `lazyRPHAST` (recursive DAG evaluation) and `lazyRPHASTMemo` (Algorithm 1
  `ComputeAndMemoizeDist` with memo table), proving exact equality with `upDownDist`
  (`lazyRPHAST_eq_upDownDist`, `lazyRPHASTMemo_correct`), and `reverseLazyRPHAST` (AILR)
  proving exact equality with forward `upDownDist` (`reverseLazyRPHAST_eq_upDownDist`).
* Appendix C.1 Perfect Customization: `reducedUpDownDist` on the reduced augmented graph
  $G^* = (V, E^*)$, proving both static edge removal (`static_perfect_customization_exact`),
  time-dependent/IMP edge removal (`td_perfect_customization_preserves_refinement`), and
  shared-topology MMP edge removal (`mmp_perfect_customization_exact`).
-/

public section

open TauCeti

namespace Papers.arxiv_2207_00381

universe u

/-! ### Contraction Hierarchy / CCH Topology (§2.2, `main.tex:287-302`) -/

/-- A Customizable Contraction Hierarchy (CCH) topology on a digraph `G`: an augmented
digraph `aug` ($G^+$) with an injective vertex importance ranking `rank` ($v_1 \prec \dots
\prec v_n$) such that `G ≤ aug` and lower triangles are closed under shortcuts
(`main.tex:288-300`). -/
@[ext]
structure CCHTopology {V : Type u} (G : Digraph V) where
  /-- The augmented digraph $G^+ = (V, E^+)$ including shortcut edges. -/
  aug : Digraph V
  /-- Vertex importance ranking (`rank u < rank v` means $u \prec v$). -/
  rank : V → ℕ
  /-- The importance ranking is a strict total order (injective into `ℕ`). -/
  rank_injective : Function.Injective rank
  /-- Every original edge of `G` is present in `aug`. -/
  base_le : G ≤ aug
  /-- Lower-triangle closure: whenever `u → x` and `x → v` are in `aug` with `x ≺ u` and
  `x ≺ v`, the shortcut `u → v` is in `aug`. -/
  triangle_closed : ∀ ⦃u x v : V⦄, aug.Adj u x → aug.Adj x v →
    rank x < rank u → rank x < rank v → aug.Adj u v

namespace CCHTopology

variable {V : Type u} {G : Digraph V} (H : CCHTopology G)

/-- The upward graph $G^\uparrow = (V, E^\uparrow)$ containing edges $uv \in E^+$ with
$u \prec v$ (`main.tex:292`). -/
@[expose]
def upGraph : Digraph V where
  Adj u v := H.aug.Adj u v ∧ H.rank u < H.rank v

/-- The downward graph $G^\downarrow = (V, E^\downarrow)$ containing edges $uv \in E^+$ with
$v \prec u$ (`main.tex:292`). -/
@[expose]
def downGraph : Digraph V where
  Adj u v := H.aug.Adj u v ∧ H.rank v < H.rank u

/-- The reversed downward graph $\overleftarrow{G^\downarrow} = (V, \overleftarrow{E^\downarrow})$
(`main.tex:292`). -/
@[expose]
def revDownGraph : Digraph V :=
  reverseDigraph H.downGraph

/-- Restriction of a static weight on `H.aug` to `H.upGraph`. -/
def upWeight (wPlus : StaticWeight H.aug) : StaticWeight H.upGraph :=
  fun _ _ h ↦ wPlus h.1

/-- Restriction of a static weight on `H.aug` to `H.downGraph`. -/
def downWeight (wPlus : StaticWeight H.aug) : StaticWeight H.downGraph :=
  fun _ _ h ↦ wPlus h.1

@[simp]
theorem upWeight_apply (wPlus : StaticWeight H.aug) {u v : V} (h : H.upGraph.Adj u v) :
    H.upWeight wPlus h = wPlus h.1 := by
  rfl

@[simp]
theorem downWeight_apply (wPlus : StaticWeight H.aug) {u v : V} (h : H.downGraph.Adj u v) :
    H.downWeight wPlus h = wPlus h.1 := by
  rfl

/-- Lift an upward walk in `H.upGraph` into `H.aug`. -/
def liftUpWalk {s : V} : ∀ {t : V}, ArrowWalk H.upGraph.AdjHom s t → ArrowWalk H.aug.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := H.aug.AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => ArrowWalk.cons (liftUpWalk p) ⟨e.down.1⟩

/-- Lift a downward walk in `H.downGraph` into `H.aug`. -/
def liftDownWalk {s : V} : ∀ {t : V}, ArrowWalk H.downGraph.AdjHom s t → ArrowWalk H.aug.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := H.aug.AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => ArrowWalk.cons (liftDownWalk p) ⟨e.down.1⟩

/-- Lifting an upward walk preserves static weight. -/
theorem staticWalkWeight_liftUpWalk (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk H.upGraph.AdjHom s t) :
    staticWalkWeight wPlus (H.liftUpWalk p) = staticWalkWeight (H.upWeight wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight wPlus (ArrowWalk.nil (Q := H.aug.AdjHom) s) =
      staticWalkWeight (H.upWeight wPlus) (ArrowWalk.nil (Q := H.upGraph.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight wPlus (ArrowWalk.cons (H.liftUpWalk p) ⟨e.down.1⟩) =
      staticWalkWeight (H.upWeight wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih, upWeight_apply]

/-- Lifting a downward walk preserves static weight. -/
theorem staticWalkWeight_liftDownWalk (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk H.downGraph.AdjHom s t) :
    staticWalkWeight wPlus (H.liftDownWalk p) = staticWalkWeight (H.downWeight wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight wPlus (ArrowWalk.nil (Q := H.aug.AdjHom) s) =
      staticWalkWeight (H.downWeight wPlus) (ArrowWalk.nil (Q := H.downGraph.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight wPlus (ArrowWalk.cons (H.liftDownWalk p) ⟨e.down.1⟩) =
      staticWalkWeight (H.downWeight wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih, downWeight_apply]

/-- Rank strictly increases along any non-empty walk in `H.upGraph`. -/
theorem rank_lt_of_upWalk {s t : V} (p : ArrowWalk H.upGraph.AdjHom s t)
    (hlen : 0 < ArrowWalk.length p) : H.rank s < H.rank t := by
  induction p with
  | nil => simp [ArrowWalk.length] at hlen
  | @cons u v p e ih =>
    cases p with
    | nil => exact e.down.2
    | cons p' e' =>
      have hprev := ih (by simp [ArrowWalk.length])
      exact lt_trans hprev e.down.2

/-- The upward graph $G^\uparrow$ is a DAG: it admits no positive-length closed walk
(`main.tex:330`). -/
theorem upGraph_acyclic {v : V} (c : ArrowWalk H.upGraph.AdjHom v v) :
    ArrowWalk.length c = 0 := by
  by_contra hne
  exact lt_irrefl (H.rank v) (H.rank_lt_of_upWalk c (Nat.pos_of_ne_zero hne))

/-- Rank strictly increases along any non-empty walk in `H.revDownGraph`
($\overleftarrow{G^\downarrow}$). -/
theorem rank_lt_of_revDownWalk {s t : V} (p : ArrowWalk H.revDownGraph.AdjHom s t)
    (hlen : 0 < ArrowWalk.length p) : H.rank s < H.rank t := by
  induction p with
  | nil => simp [ArrowWalk.length] at hlen
  | @cons u v p e ih =>
    cases p with
    | nil => exact e.down.2
    | cons p' e' =>
      have hprev := ih (by simp [ArrowWalk.length])
      exact lt_trans hprev e.down.2

/-- The reversed downward graph $\overleftarrow{G^\downarrow}$ is a DAG (`main.tex:446`). -/
theorem revDownGraph_acyclic {v : V} (c : ArrowWalk H.revDownGraph.AdjHom v v) :
    ArrowWalk.length c = 0 := by
  by_contra hne
  exact lt_irrefl (H.rank v) (H.rank_lt_of_revDownWalk c (Nat.pos_of_ne_zero hne))

/-- Maximum rank over all vertices in a finite type `V` (0 if `V` is empty). -/
def maxRank [Fintype V] : ℕ :=
  Finset.univ.sup H.rank

/-- Every vertex rank is at most `H.maxRank`. -/
theorem rank_le_maxRank [Fintype V] (v : V) : H.rank v ≤ H.maxRank :=
  Finset.le_sup (f := H.rank) (Finset.mem_univ v)

end CCHTopology

/-! ### Lower-Ranked Path Distances and Valley-Elimination Up-Down Decomposition -/

/-- All internal vertices (other than the endpoints `u`, `v`) of a walk `p` from `u` to `v`
have rank strictly below both `rank u` and `rank v` (`main.tex:290, 965`). -/
def HasLowerInternal {V : Type u} {G : Digraph V} (rank : V → ℕ) (u v : V)
    (p : ArrowWalk G.AdjHom u v) : Prop :=
  ∀ x ∈ ArrowWalk.vertices p, x ≠ u → x ≠ v → rank x < rank u ∧ rank x < rank v

/-- Characterization of `HasLowerInternal` for downstream modules. -/
theorem hasLowerInternal_iff {V : Type u} {G : Digraph V} {rank : V → ℕ} {u v : V}
    {p : ArrowWalk G.AdjHom u v} :
    HasLowerInternal rank u v p ↔
      ∀ x ∈ ArrowWalk.vertices p, x ≠ u → x ≠ v → rank x < rank u ∧ rank x < rank v := by
  rfl

/-- Every single-edge walk trivially satisfies `HasLowerInternal`. -/
theorem hasLowerInternal_single {V : Type u} {G : Digraph V} (rank : V → ℕ)
    {u v : V} (e : G.AdjHom u v) :
    HasLowerInternal rank u v (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) := by
  intro x hx hxu hxv
  rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append, List.mem_append,
    List.mem_singleton, List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact absurd rfl hxu
  · exact absurd rfl hxv

/-- Gluing two lower-internal walks through a lower-ranked valley `x` (`rank x < rank u, rank v`)
yields a lower-internal walk from `u` to `v`. -/
theorem hasLowerInternal_comp_of_valley {V : Type u} {G : Digraph V} {rank : V → ℕ}
    {u x v : V} {p₁ : ArrowWalk G.AdjHom u x} {p₂ : ArrowWalk G.AdjHom x v}
    (h₁ : HasLowerInternal rank u x p₁) (h₂ : HasLowerInternal rank x v p₂)
    (hxu : rank x < rank u) (hxv : rank x < rank v) :
    HasLowerInternal rank u v (ArrowWalk.comp p₁ p₂) := by
  intro y hy hyu hyv
  rw [ArrowWalk.vertices_comp, List.mem_append] at hy
  by_cases hyx : y = x
  · subst hyx; exact ⟨hxu, hxv⟩
  · rcases hy with hy₁ | hy₂
    · have hmem₁ : y ∈ ArrowWalk.vertices p₁ := List.mem_of_mem_dropLast hy₁
      have ⟨_, hlt_x⟩ := h₁ y hmem₁ hyu hyx
      exact ⟨lt_trans hlt_x hxu, lt_trans hlt_x hxv⟩
    · have ⟨hlt_x, _⟩ := h₂ y hy₂ hyx hyv
      exact ⟨lt_trans hlt_x hxu, lt_trans hlt_x hxv⟩

/-- Shortest time-dependent travel time $\mathcal{D}^\prec_w(u, v, \tau)$ along paths whose
internal vertices all have rank strictly below `u` and `v` (`main.tex:965, 977`). -/
noncomputable def tdDistLower {V : Type u} (G : Digraph V) (w : TDWeight G)
    (rank : V → ℕ) (u v : V) (τ : ℤ) : ℕ∞ :=
  ⨅ p : {p : ArrowWalk G.AdjHom u v // HasLowerInternal rank u v p}, (travelTime w p.1 τ : ℕ∞)

/-- Shortest static travel time $\mathcal{D}^\prec_w(u, v)$ along paths whose internal vertices
all have rank strictly below `u` and `v` (`main.tex:965`). -/
noncomputable def staticDistLower {V : Type u} (G : Digraph V) (w : StaticWeight G)
    (rank : V → ℕ) (u v : V) : ℕ∞ :=
  ⨅ p : {p : ArrowWalk G.AdjHom u v // HasLowerInternal rank u v p}, (staticWalkWeight w p.1 : ℕ∞)

/-- Every lower-internal walk upper-bounds `tdDistLower`. -/
theorem tdDistLower_le_travelTime {V : Type u} {G : Digraph V} (w : TDWeight G)
    {rank : V → ℕ} {u v : V} (p : ArrowWalk G.AdjHom u v)
    (hp : HasLowerInternal rank u v p) (τ : ℤ) :
    tdDistLower G w rank u v τ ≤ (travelTime w p τ : ℕ∞) :=
  iInf_le (fun q : {q : ArrowWalk G.AdjHom u v // HasLowerInternal rank u v q} ↦
    (travelTime w q.1 τ : ℕ∞)) ⟨p, hp⟩

/-- Every lower-internal walk upper-bounds `staticDistLower`. -/
theorem staticDistLower_le_walkWeight {V : Type u} {G : Digraph V} (w : StaticWeight G)
    {rank : V → ℕ} {u v : V} (p : ArrowWalk G.AdjHom u v)
    (hp : HasLowerInternal rank u v p) :
    staticDistLower G w rank u v ≤ (staticWalkWeight w p : ℕ∞) :=
  iInf_le (fun q : {q : ArrowWalk G.AdjHom u v // HasLowerInternal rank u v q} ↦
    (staticWalkWeight w q.1 : ℕ∞)) ⟨p, hp⟩

/-- `tdDist` is always `≤ tdDistLower`. -/
theorem tdDist_le_tdDistLower {V : Type u} (G : Digraph V) (w : TDWeight G)
    (rank : V → ℕ) (u v : V) (τ : ℤ) :
    tdDist G w u v τ ≤ tdDistLower G w rank u v τ :=
  le_iInf fun p ↦ tdDist_le_travelTime w p.1 τ

/-- `staticDist` is always `≤ staticDistLower`. -/
theorem staticDist_le_staticDistLower {V : Type u} (G : Digraph V) (w : StaticWeight G)
    (rank : V → ℕ) (u v : V) :
    staticDist G w u v ≤ staticDistLower G w rank u v :=
  le_iInf fun p ↦ staticDist_le_walkWeight w p.1

/-- `d ≤ staticDistLower G w rank u v` iff `d ≤ staticWalkWeight w p` for every lower-internal
walk `p` from `u` to `v`. -/
theorem le_staticDistLower_iff {V : Type u} {G : Digraph V} {w : StaticWeight G}
    {rank : V → ℕ} {u v : V} {d : ℕ∞} :
    d ≤ staticDistLower G w rank u v ↔
      ∀ p : ArrowWalk G.AdjHom u v, HasLowerInternal rank u v p →
        d ≤ (staticWalkWeight w p : ℕ∞) := by
  constructor
  · intro h p hp
    exact le_trans h (staticDistLower_le_walkWeight w p hp)
  · intro h
    exact le_iInf fun p ↦ h p.1 p.2

/-- Monotonicity of `tdDistLower` in the weight function (requires `w₁` FIFO so travel time is
monotone in edge weights). -/
theorem tdDistLower_mono_weight {V : Type u} {G : Digraph V} {w₁ w₂ : TDWeight G}
    (h₁ : IsFIFO G w₁) (hle : ∀ ⦃u v : V⦄ (h : G.Adj u v) (τ : ℤ), w₁ h τ ≤ w₂ h τ)
    (rank : V → ℕ) (u v : V) (τ : ℤ) :
    tdDistLower G w₁ rank u v τ ≤ tdDistLower G w₂ rank u v τ :=
  le_iInf fun p ↦
    le_trans (tdDistLower_le_travelTime w₁ p.1 p.2 τ)
      (ENat.natCast_le_natCast.2 (travelTime_mono_weight h₁ hle p.1 τ))

/-- `d ≤ tdDistLower G w rank u v τ` iff `d ≤ travelTime w p τ` for every lower-internal walk `p`
from `u` to `v`. -/
theorem le_tdDistLower_iff {V : Type u} {G : Digraph V} {w : TDWeight G}
    {rank : V → ℕ} {u v : V} {τ : ℤ} {d : ℕ∞} :
    d ≤ tdDistLower G w rank u v τ ↔
      ∀ p : ArrowWalk G.AdjHom u v, HasLowerInternal rank u v p →
        d ≤ (travelTime w p τ : ℕ∞) := by
  constructor
  · intro h p hp
    exact le_trans h (tdDistLower_le_travelTime w p hp τ)
  · intro h
    exact le_iInf fun p ↦ h p.1 p.2

/-- `ShortcutRefines aug rank s p q` states that `q : ArrowWalk aug.AdjHom s t` shortcuts a
base walk `p : ArrowWalk G.AdjHom s t` into consecutive lower-internal subpaths: each edge
`u → v` of `q` corresponds to a subpath `r` of `p` satisfying `HasLowerInternal rank u v r`. -/
inductive ShortcutRefines {V : Type u} {G : Digraph V} (aug : Digraph V) (rank : V → ℕ)
    (s : V) : ∀ {t : V}, ArrowWalk G.AdjHom s t → ArrowWalk aug.AdjHom s t → Prop
  | nil : ShortcutRefines aug rank s (ArrowWalk.nil (Q := G.AdjHom) s)
      (ArrowWalk.nil (Q := aug.AdjHom) s)
  | cons {u v : V} {p : ArrowWalk G.AdjHom s u} {r : ArrowWalk G.AdjHom u v}
      {q : ArrowWalk aug.AdjHom s u} (e : aug.AdjHom u v) :
      ShortcutRefines aug rank s p q →
      HasLowerInternal rank u v r →
      ShortcutRefines aug rank s (ArrowWalk.comp p r) (ArrowWalk.cons q e)

/-- Lift a base walk `p` in `G` to `H.aug` using `H.base_le`. -/
def liftBaseWalk {V : Type u} {G : Digraph V} (H : CCHTopology G) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → ArrowWalk H.aug.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := H.aug.AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      ArrowWalk.cons (liftBaseWalk H p) ⟨H.base_le e.down⟩

/-- Lifting a base walk preserves its vertex list. -/
theorem vertices_liftBaseWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    ArrowWalk.vertices (liftBaseWalk H p) = ArrowWalk.vertices p := by
  induction p with
  | nil =>
    change ArrowWalk.vertices (ArrowWalk.nil (Q := H.aug.AdjHom) s) =
      ArrowWalk.vertices (ArrowWalk.nil (Q := G.AdjHom) s)
    simp
  | cons p e ih =>
    change ArrowWalk.vertices (ArrowWalk.cons (liftBaseWalk H p) ⟨H.base_le e.down⟩) =
      ArrowWalk.vertices (ArrowWalk.cons p e)
    rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ih]

/-- Every base walk `p` is refined by `liftBaseWalk H p`. -/
theorem shortcutRefines_liftBaseWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    ShortcutRefines H.aug H.rank s p (liftBaseWalk H p) := by
  induction p with
  | nil => exact ShortcutRefines.nil
  | @cons u v p e ih =>
    have hcomp : ArrowWalk.comp p (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) =
        ArrowWalk.cons p e := rfl
    change ShortcutRefines H.aug H.rank s (ArrowWalk.cons p e)
      (ArrowWalk.cons (liftBaseWalk H p) ⟨H.base_le e.down⟩)
    rw [← hcomp]
    exact ShortcutRefines.cons ⟨H.base_le e.down⟩ ih (hasLowerInternal_single H.rank e)

/-- A walk in `H.aug` is *up-down* if it decomposes as `pUp` in `H.upGraph` followed by
`pDown` in `H.downGraph` (`main.tex:293`). -/
def IsUpDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G) {s t : V}
    (q : ArrowWalk H.aug.AdjHom s t) : Prop :=
  ∃ (peak : V) (pUp : ArrowWalk H.upGraph.AdjHom s peak)
    (pDown : ArrowWalk H.downGraph.AdjHom peak t),
    ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown) = q

/-- Either a simple walk `q` in `H.aug` is already up-down, or it contains a strict valley
`a → x → b` with `H.rank x < H.rank a` and `H.rank x < H.rank b`. -/
private theorem isUpDown_or_exists_valley {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (q : ArrowWalk H.aug.AdjHom s t) (hpath : ArrowWalk.IsPath q) :
    IsUpDownWalk H q ∨
      ∃ (a x b : V) (q₁ : ArrowWalk H.aug.AdjHom s a) (e₁ : H.aug.AdjHom a x)
        (e₂ : H.aug.AdjHom x b) (q₂ : ArrowWalk H.aug.AdjHom b t),
        ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂ = q ∧
        H.rank x < H.rank a ∧ H.rank x < H.rank b := by
  induction q with
  | nil =>
    exact Or.inl ⟨s, ArrowWalk.nil (Q := H.upGraph.AdjHom) s,
      ArrowWalk.nil (Q := H.downGraph.AdjHom) s, rfl⟩
  | @cons x b q' e₂ ih =>
    have hpath' : ArrowWalk.IsPath q' := by
      rw [ArrowWalk.isPath_def] at hpath ⊢
      change (ArrowWalk.vertices (ArrowWalk.cons q' e₂)).Nodup at hpath
      rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hpath
      exact (List.nodup_append.1 hpath).1
    have hxb : x ≠ b := by
      intro heq
      subst heq
      have hnodup : (ArrowWalk.vertices (ArrowWalk.cons q' e₂)).Nodup :=
        (ArrowWalk.isPath_def _).1 hpath
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append] at hnodup
      have hxmem : x ∈ ArrowWalk.vertices q' := by
        have hlast := ArrowWalk.vertices_getLast? q'
        exact List.mem_of_getLast? hlast
      exact hnodup.2.2 x hxmem x (List.mem_singleton_self x) rfl
    rcases ih hpath' with ⟨peak, pUp, pDown, hcomp⟩ |
        ⟨a, y, c, q₁, f₁, f₂, q₂, hcomp, hy1, hy2⟩
    · have hrank_ne : H.rank x ≠ H.rank b := fun heq ↦ hxb (H.rank_injective heq)
      rcases lt_or_gt_of_ne hrank_ne with hup | hdn
      · cases pDown with
        | nil =>
          left
          refine ⟨b, ArrowWalk.cons pUp ⟨⟨e₂.down, hup⟩⟩,
            ArrowWalk.nil (Q := H.downGraph.AdjHom) b, ?_⟩
          change ArrowWalk.cons (H.liftUpWalk pUp) ⟨e₂.down⟩ = ArrowWalk.cons q' e₂
          change H.liftUpWalk pUp = q' at hcomp
          rw [hcomp]
          rfl
        | @cons a _ pDown' e₁ =>
          right
          refine ⟨a, x, b, ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown'),
            ⟨e₁.down.1⟩, e₂, ArrowWalk.nil (Q := H.aug.AdjHom) b, ?_, e₁.down.2, hup⟩
          change ArrowWalk.cons
            (ArrowWalk.cons (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown'))
              ⟨e₁.down.1⟩) e₂ = ArrowWalk.cons q' e₂
          change ArrowWalk.cons (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown'))
            ⟨e₁.down.1⟩ = q' at hcomp
          rw [hcomp]
      · left
        refine ⟨peak, pUp, ArrowWalk.cons pDown ⟨⟨e₂.down, hdn⟩⟩, ?_⟩
        change ArrowWalk.cons (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown))
          ⟨e₂.down⟩ = ArrowWalk.cons q' e₂
        rw [hcomp]
        rfl
    · right
      refine ⟨a, y, c, q₁, f₁, f₂, ArrowWalk.cons q₂ e₂, ?_, hy1, hy2⟩
      change ArrowWalk.cons
        (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ f₁) f₂) q₂) e₂ = ArrowWalk.cons q' e₂
      rw [hcomp]

/-- Contracting a single valley `a → x → b` in a `ShortcutRefines` walk produces a strictly
shorter simple `ShortcutRefines` walk. -/
private theorem contract_valley_shortcutRefines {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t a x b : V} {p : ArrowWalk G.AdjHom s t}
    {q₁ : ArrowWalk H.aug.AdjHom s a} {e₁ : H.aug.AdjHom a x} {e₂ : H.aug.AdjHom x b}
    {q₂ : ArrowWalk H.aug.AdjHom b t}
    (href : ShortcutRefines H.aug H.rank s p
      (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂))
    (hpath : ArrowWalk.IsPath (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂))
    (hxa : H.rank x < H.rank a) (hxb : H.rank x < H.rank b) :
    let e' : H.aug.AdjHom a b := ⟨H.triangle_closed e₁.down e₂.down hxa hxb⟩
    let q' := ArrowWalk.comp (ArrowWalk.cons q₁ e') q₂
    ShortcutRefines H.aug H.rank s p q' ∧ ArrowWalk.IsPath q' ∧
      ArrowWalk.length q' <
        ArrowWalk.length (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂) := by
  intro e' q'
  -- First prove `ShortcutRefines` by induction on `q₂`
  have href' : ∀ {t' : V} (p' : ArrowWalk G.AdjHom s t') (q₂' : ArrowWalk H.aug.AdjHom b t'),
      ShortcutRefines H.aug H.rank s p'
        (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂') →
      ShortcutRefines H.aug H.rank s p' (ArrowWalk.comp (ArrowWalk.cons q₁ e') q₂') := by
    intro t' p' q₂' h
    induction q₂' with
    | nil =>
      cases h with
      | @cons _ _ _ r₂ _ _ h₁ hr₂ =>
        cases h₁ with
        | @cons _ _ p₀ r₁ _ _ h₀ hr₁ =>
          have hassoc : ArrowWalk.comp (ArrowWalk.comp p₀ r₁) r₂ =
              ArrowWalk.comp p₀ (ArrowWalk.comp r₁ r₂) :=
            @Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ p₀ r₁ r₂
          rw [hassoc]
          exact ShortcutRefines.cons e' h₀
            (hasLowerInternal_comp_of_valley hr₁ hr₂ hxa hxb)
    | cons q₂' f ih =>
      cases h with
      | cons _ hprev hr =>
        exact ShortcutRefines.cons f (ih _ hprev) hr
  -- Next prove `ArrowWalk.IsPath q'` (its vertex list is `q.vertices` with `x` deleted!)
  have hpath' : ArrowWalk.IsPath q' := by
    rw [ArrowWalk.isPath_def] at hpath ⊢
    dsimp only [q']
    rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_concat] at hpath ⊢
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.append_assoc] at hpath
    have hnodup₁ := (List.nodup_append.1 hpath).1
    have hnodup₂ := (List.nodup_append.1 hpath).2.1
    have hdisj := (List.nodup_append.1 hpath).2.2
    rw [List.nodup_append]
    refine ⟨hnodup₁, (List.nodup_append.1 hnodup₂).2.1, ?_⟩
    intro u hu v hv
    exact hdisj u hu v (List.mem_append_right [x] hv)
  -- Finally prove length drops by 1
  have hlen : ArrowWalk.length q' <
      ArrowWalk.length (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.cons q₁ e₁) e₂) q₂) := by
    dsimp only [q']
    simp only [ArrowWalk.length, Quiver.Path.length_comp, Quiver.Path.length_cons]
    omega
  exact ⟨href' p q₂ href, hpath', hlen⟩

/-- **Valley-Elimination Up-Down Decomposition Theorem** (`main.tex:293`):
For every simple walk `p : ArrowWalk G.AdjHom s t` and CCH topology `H`, there exists an
up-down walk `q = pUp · pDown` in `H.aug` that refines `p` (`ShortcutRefines H.aug H.rank s p q`)
by grouping consecutive lower-internal subpaths. -/
theorem exists_upDown_shortcutRefines {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (hpath : ArrowWalk.IsPath p) :
    ∃ (peak : V) (pUp : ArrowWalk H.upGraph.AdjHom s peak)
      (pDown : ArrowWalk H.downGraph.AdjHom peak t),
      ShortcutRefines H.aug H.rank s p
        (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown)) := by
  suffices ∀ (n : ℕ) (q : ArrowWalk H.aug.AdjHom s t),
      ArrowWalk.length q ≤ n →
      ShortcutRefines H.aug H.rank s p q →
      ArrowWalk.IsPath q →
      ∃ (peak : V) (pUp : ArrowWalk H.upGraph.AdjHom s peak)
        (pDown : ArrowWalk H.downGraph.AdjHom peak t),
        ShortcutRefines H.aug H.rank s p
          (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown)) by
    have hqPath : ArrowWalk.IsPath (liftBaseWalk H p) := by
      rw [ArrowWalk.isPath_def, vertices_liftBaseWalk]
      exact (ArrowWalk.isPath_def p).1 hpath
    exact this (ArrowWalk.length (liftBaseWalk H p)) (liftBaseWalk H p) le_rfl
      (shortcutRefines_liftBaseWalk H p) hqPath
  intro n
  induction n with
  | zero =>
    intro q hlen href hqPath
    rcases isUpDown_or_exists_valley H q hqPath with ⟨peak, pUp, pDown, rfl⟩ |
        ⟨a, x, b, q₁, e₁, e₂, q₂, hcomp, _, _⟩
    · exact ⟨peak, pUp, pDown, href⟩
    · exfalso
      rw [← hcomp] at hlen
      simp only [ArrowWalk.length, Quiver.Path.length_comp, Quiver.Path.length_cons] at hlen
      omega
  | succ n ih =>
    intro q hlen href hqPath
    rcases isUpDown_or_exists_valley H q hqPath with ⟨peak, pUp, pDown, rfl⟩ |
        ⟨a, x, b, q₁, e₁, e₂, q₂, hcomp, hxa, hxb⟩
    · exact ⟨peak, pUp, pDown, href⟩
    · rw [← hcomp] at href hqPath hlen
      obtain ⟨href', hqPath', hlt⟩ := contract_valley_shortcutRefines H href hqPath hxa hxb
      exact ih _ (by omega) href' hqPath'

/-- **Shortcut-Refinement Static Weight Bound**: if every shortcut edge `e` of `H.aug` has
weight `w⁺ e ≤ staticDistLower G w H.rank`, then every `ShortcutRefines` walk has weight at
most the weight of the original walk `p`. -/
theorem staticWalkWeight_le_of_shortcutRefines {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : StaticWeight G} {wPlus : StaticWeight H.aug}
    (hwPlus : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), (wPlus h : ℕ∞) ≤ staticDistLower G w H.rank u v)
    {s t : V} {p : ArrowWalk G.AdjHom s t} {q : ArrowWalk H.aug.AdjHom s t}
    (href : ShortcutRefines H.aug H.rank s p q) :
    staticWalkWeight wPlus q ≤ staticWalkWeight w p := by
  induction href with
  | nil => simp
  | @cons u v p r q e _ hr ih =>
    rw [staticWalkWeight_cons, staticWalkWeight_comp]
    have hedge : wPlus e.down ≤ staticWalkWeight w r :=
      ENat.natCast_le_natCast.1 (le_trans (hwPlus e.down) (staticDistLower_le_walkWeight w r hr))
    omega

/-- **Shortcut-Refinement Time-Dependent Weight Bound** (powers IMP in §3.2):
for any walk `p` refined by `q` and any static edge weight `wEdge` on `H.aug`, if on every
edge `u → v` of `q` covering subpath `r` after prefix `p₁` of `p` we have
`wEdge(u → v) ≤ travelTime w r (arrivalTime w p₁ τ)`, then `staticWalkWeight wEdge q ≤
travelTime w p τ`. -/
theorem staticWalkWeight_le_travelTime_of_shortcutRefines {V : Type u} {G : Digraph V}
    {aug : Digraph V} {rank : V → ℕ} {w : TDWeight G} {wEdge : StaticWeight aug}
    {s t : V} {p : ArrowWalk G.AdjHom s t} {q : ArrowWalk aug.AdjHom s t} {τ : ℤ}
    (href : ShortcutRefines aug rank s p q)
    (hbound : ∀ {u v : V} (p₁ : ArrowWalk G.AdjHom s u) (r : ArrowWalk G.AdjHom u v)
      (p₂ : ArrowWalk G.AdjHom v t) (h : aug.Adj u v),
      ArrowWalk.comp (ArrowWalk.comp p₁ r) p₂ = p →
      HasLowerInternal rank u v r →
      wEdge h ≤ travelTime w r (arrivalTime w p₁ τ)) :
    staticWalkWeight wEdge q ≤ travelTime w p τ := by
  induction href with
  | nil => simp
  | @cons u v p₁ r q₁ e _ hr ih =>
    rw [staticWalkWeight_cons, travelTime_comp]
    have hprev : staticWalkWeight wEdge q₁ ≤ travelTime w p₁ τ := ih fun pₐ rₐ p_b h heq hrₐ ↦ by
      refine hbound pₐ rₐ (ArrowWalk.comp p_b r) h ?_ hrₐ
      have hassoc : ArrowWalk.comp (ArrowWalk.comp pₐ rₐ) (ArrowWalk.comp p_b r) =
          ArrowWalk.comp (ArrowWalk.comp (ArrowWalk.comp pₐ rₐ) p_b) r :=
        (@Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ _ _ _).symm
      rw [hassoc, heq]
    have hedge : wEdge e.down ≤ travelTime w r (arrivalTime w p₁ τ) :=
      hbound p₁ r (ArrowWalk.nil (Q := G.AdjHom) v) e.down rfl hr
    omega

/-! ### Up-Down Distances, Static CH Exactness, and Lazy RPHAST (Algorithm 1) -/

/-- Minimum up-down path distance between `s` and `t` in `H` under static shortcut weights
`wPlus` (`main.tex:293`). -/
noncomputable def upDownDist {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (s t : V) : ℕ∞ :=
  ⨅ peak : V, staticDist H.upGraph (H.upWeight wPlus) s peak +
    staticDist H.downGraph (H.downWeight wPlus) peak t

/-- Every up-down pair `(pUp, pDown)` upper-bounds `upDownDist`. -/
theorem upDownDist_le_add {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) {s peak t : V}
    (pUp : ArrowWalk H.upGraph.AdjHom s peak) (pDown : ArrowWalk H.downGraph.AdjHom peak t) :
    upDownDist H wPlus s t ≤
      (staticWalkWeight (H.upWeight wPlus) pUp : ℕ∞) +
        (staticWalkWeight (H.downWeight wPlus) pDown : ℕ∞) :=
  le_trans
    (iInf_le (fun pk ↦ staticDist H.upGraph (H.upWeight wPlus) s pk +
      staticDist H.downGraph (H.downWeight wPlus) pk t) peak)
    (add_le_add (staticDist_le_walkWeight (H.upWeight wPlus) pUp)
      (staticDist_le_walkWeight (H.downWeight wPlus) pDown))

/-- Monotonicity of `upDownDist` in the shortcut weight function. -/
theorem upDownDist_mono_weight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {w₁ w₂ : StaticWeight H.aug}
    (hle : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), w₁ h ≤ w₂ h) (s t : V) :
    upDownDist H w₁ s t ≤ upDownDist H w₂ s t := by
  refine le_iInf fun peak ↦ le_trans (iInf_le _ peak) (add_le_add ?_ ?_)
  · exact staticDist_mono_weight (G := H.upGraph) (fun _ _ h ↦ hle h.1) s peak
  · exact staticDist_mono_weight (G := H.downGraph) (fun _ _ h ↦ hle h.1) peak t

/-- Characterization of lower bounds on `upDownDist`. -/
theorem le_upDownDist_iff {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {wPlus : StaticWeight H.aug} {s t : V} {d : ℕ∞} :
    d ≤ upDownDist H wPlus s t ↔
      ∀ peak : V,
        d ≤ staticDist H.upGraph (H.upWeight wPlus) s peak +
          staticDist H.downGraph (H.downWeight wPlus) peak t := by
  constructor
  · intro h peak
    exact le_trans h (iInf_le _ peak)
  · intro h
    exact le_iInf h

/-- A valid static CH/CCH customization `wPlus` satisfies
$\mathcal{D}_w(u, v) \le w^+(uv) \le \mathcal{D}^\prec_w(u, v)$ for all edges `uv ∈ E⁺`
(`main.tex:291, 965`). -/
def IsValidStaticCH {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (w : StaticWeight G) (wPlus : StaticWeight H.aug) : Prop :=
  ∀ ⦃u v : V⦄ (h : H.aug.Adj u v),
    staticDist G w u v ≤ (wPlus h : ℕ∞) ∧ (wPlus h : ℕ∞) ≤ staticDistLower G w H.rank u v

/-- Characterization of `IsValidStaticCH` for downstream modules. -/
theorem isValidStaticCH_iff {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : StaticWeight G} {wPlus : StaticWeight H.aug} :
    IsValidStaticCH H w wPlus ↔
      ∀ ⦃u v : V⦄ (h : H.aug.Adj u v),
        staticDist G w u v ≤ (wPlus h : ℕ∞) ∧ (wPlus h : ℕ∞) ≤ staticDistLower G w H.rank u v := by
  rfl

/-- **Static CH / CCH Up-Down Exactness Theorem** (`main.tex:293`):
under any valid static CH customization `wPlus`, `upDownDist H wPlus s t = staticDist G w s t`. -/
theorem upDownDist_eq_staticDist {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : StaticWeight G} {wPlus : StaticWeight H.aug}
    (hch : IsValidStaticCH H w wPlus) (s t : V) :
    upDownDist H wPlus s t = staticDist G w s t := by
  apply le_antisymm
  · cases hd : staticDist G w s t with
    | top => exact le_top
    | coe d =>
      have htd : tdDist G (staticToTD w) s t 0 = d := by rw [tdDist_staticToTD]; exact hd
      obtain ⟨p, hpPath, _, hpTime⟩ :=
        exists_simple_prefixOptimal_walk (isFIFO_staticToTD G w) htd
      rw [travelTime_staticToTD] at hpTime
      obtain ⟨peak, pUp, pDown, href⟩ := exists_upDown_shortcutRefines H p hpPath
      have hle := staticWalkWeight_le_of_shortcutRefines (fun _ _ h ↦ (hch h).2) href
      rw [staticWalkWeight_comp, H.staticWalkWeight_liftUpWalk, H.staticWalkWeight_liftDownWalk,
        hpTime] at hle
      calc upDownDist H wPlus s t
          ≤ (staticWalkWeight (H.upWeight wPlus) pUp : ℕ∞) +
              (staticWalkWeight (H.downWeight wPlus) pDown : ℕ∞) :=
            upDownDist_le_add H wPlus pUp pDown
        _ = ((staticWalkWeight (H.upWeight wPlus) pUp +
              staticWalkWeight (H.downWeight wPlus) pDown : ℕ) : ℕ∞) := by rw [Nat.cast_add]
        _ ≤ (d : ℕ∞) := ENat.natCast_le_natCast.2 hle
  · have hwalk_ge : ∀ {a b : V} (q : ArrowWalk H.aug.AdjHom a b),
        staticDist G w a b ≤ (staticWalkWeight wPlus q : ℕ∞) := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y q' e ih =>
        rw [staticWalkWeight_cons, Nat.cast_add]
        exact le_trans (staticDist_triangle w a x y) (add_le_add ih (hch e.down).1)
    refine le_iInf fun peak ↦ ?_
    cases h₁ : staticDist H.upGraph (H.upWeight wPlus) s peak with
    | top => simp
    | coe d₁ =>
      cases h₂ : staticDist H.downGraph (H.downWeight wPlus) peak t with
      | top => simp
      | coe d₂ =>
        obtain ⟨pUp, hpUp⟩ := exists_walk_staticDist_eq h₁
        obtain ⟨pDown, hpDown⟩ := exists_walk_staticDist_eq h₂
        have hq := hwalk_ge (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown))
        rw [staticWalkWeight_comp, H.staticWalkWeight_liftUpWalk, H.staticWalkWeight_liftDownWalk,
          hpUp, hpDown, Nat.cast_add] at hq
        exact hq

/-- **Lazy RPHAST** recursive DAG evaluation (Algorithm 1, `main.tex:305-321`):
given backward distances `downDist` on $G^\downarrow$, recursively computes
`D[u] = min(downDist u, min_{uv ∈ E^↑} (wPlus(uv) + D[v]))` by well-founded recursion on the
DAG $G^\uparrow$. -/
noncomputable def lazyRPHAST {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞) (u : V) : ℕ∞ :=
  min (downDist u)
    (⨅ v : {v : V // H.upGraph.Adj u v},
      (wPlus v.2.1 : ℕ∞) + lazyRPHAST H wPlus downDist v.1)
termination_by H.maxRank - H.rank u
decreasing_by
  have h1 : H.rank u < H.rank v.1 := v.2.2
  have h2 : H.rank v.1 ≤ H.maxRank := H.rank_le_maxRank v.1
  omega

/-- Unfolding equation for `lazyRPHAST` (`main.tex:312-315`). -/
theorem lazyRPHAST_eq {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞) (u : V) :
    lazyRPHAST H wPlus downDist u =
      min (downDist u)
        (⨅ v : {v : V // H.upGraph.Adj u v},
          (wPlus v.2.1 : ℕ∞) + lazyRPHAST H wPlus downDist v.1) :=
  lazyRPHAST.eq_1 H wPlus downDist u

/-- `lazyRPHAST` is at most `downDist u`. -/
theorem lazyRPHAST_le_downDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞) (u : V) :
    lazyRPHAST H wPlus downDist u ≤ downDist u := by
  rw [lazyRPHAST_eq H wPlus downDist u]
  exact min_le_left _ _

/-- Upward-edge relaxation inequality for `lazyRPHAST`. -/
theorem lazyRPHAST_le_upEdge {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞) {u v : V} (h : H.upGraph.Adj u v) :
    lazyRPHAST H wPlus downDist u ≤ (wPlus h.1 : ℕ∞) + lazyRPHAST H wPlus downDist v := by
  rw [lazyRPHAST_eq]
  exact le_trans (min_le_right _ _)
    (iInf_le (fun x : {x : V // H.upGraph.Adj u x} ↦
      (wPlus x.2.1 : ℕ∞) + lazyRPHAST H wPlus downDist x.1) ⟨v, h⟩)

/-- **General Lazy RPHAST Representation Theorem**: for any backward distance function
`downDist : V → ℕ∞`, `lazyRPHAST` computes the exact minimum over all peaks of
`staticDist H.upGraph (H.upWeight wPlus) u peak + downDist peak`. -/
theorem lazyRPHAST_eq_iInf_up {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞) (u : V) :
    lazyRPHAST H wPlus downDist u =
      ⨅ peak : V, staticDist H.upGraph (H.upWeight wPlus) u peak + downDist peak := by
  apply le_antisymm
  · have hstep : ∀ {c d : V} (q : ArrowWalk H.upGraph.AdjHom c d),
        lazyRPHAST H wPlus downDist c ≤
          (staticWalkWeight (H.upWeight wPlus) q : ℕ∞) + lazyRPHAST H wPlus downDist d := by
      intro c d q
      induction q with
      | nil =>
        change lazyRPHAST H wPlus downDist c ≤
          (staticWalkWeight (H.upWeight wPlus) (ArrowWalk.nil (Q := H.upGraph.AdjHom) c) : ℕ∞) +
            lazyRPHAST H wPlus downDist c
        simp
      | @cons y₁ y₂ q' f ihq =>
        calc lazyRPHAST H wPlus downDist c
            ≤ (staticWalkWeight (H.upWeight wPlus) q' : ℕ∞) +
                lazyRPHAST H wPlus downDist y₁ := ihq
          _ ≤ (staticWalkWeight (H.upWeight wPlus) q' : ℕ∞) +
                ((wPlus f.down.1 : ℕ∞) + lazyRPHAST H wPlus downDist y₂) :=
              add_le_add_right (lazyRPHAST_le_upEdge H wPlus downDist f.down) _
          _ = (staticWalkWeight (H.upWeight wPlus) (ArrowWalk.cons q' f) : ℕ∞) +
                lazyRPHAST H wPlus downDist y₂ := by
              rw [staticWalkWeight_cons, Nat.cast_add, add_assoc]; rfl
    refine le_iInf fun peak ↦ ?_
    cases h₁ : staticDist H.upGraph (H.upWeight wPlus) u peak with
    | top => simp
    | coe d₁ =>
      obtain ⟨pUp, hpUp⟩ := exists_walk_staticDist_eq h₁
      simpa [hpUp] using le_trans (hstep pUp)
        (add_le_add_right (lazyRPHAST_le_downDist H wPlus downDist peak) _)
  · suffices ∀ (k : ℕ) (x : V), H.maxRank - H.rank x ≤ k →
        (⨅ peak : V, staticDist H.upGraph (H.upWeight wPlus) x peak + downDist peak) ≤
          lazyRPHAST H wPlus downDist x from
      this (H.maxRank - H.rank u) u le_rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hk
      rw [lazyRPHAST_eq]
      refine le_min ?_ ?_
      · exact le_trans (iInf_le _ x) (by simp)
      · refine le_iInf fun v ↦ ?_
        have h1 : H.rank x < H.rank v.1 := v.2.2
        have h2 : H.rank v.1 ≤ H.maxRank := H.rank_le_maxRank v.1
        have hih := ih (H.maxRank - H.rank v.1) (by omega) v.1 le_rfl
        calc (⨅ peak : V, staticDist H.upGraph (H.upWeight wPlus) x peak + downDist peak)
            ≤ (H.upWeight wPlus v.2 : ℕ∞) +
                (⨅ peak : V, staticDist H.upGraph (H.upWeight wPlus) v.1 peak + downDist peak) := by
              rw [ENat.add_iInf]
              refine le_iInf fun peak ↦ ?_
              have htri := staticDist_le_edge_add (t := peak) (H.upWeight wPlus) v.2
              exact le_trans (iInf_le _ peak) (by rw [← add_assoc]; exact add_le_add_left htri _)
          _ ≤ (wPlus v.2.1 : ℕ∞) + lazyRPHAST H wPlus downDist v.1 := by
              rw [H.upWeight_apply]; exact add_le_add_right hih _

/-- **Lazy RPHAST Correctness Theorem** (`main.tex:323-331`):
when `downDist u = staticDist H.downGraph (H.downWeight wPlus) u t` (equivalently, backward
Dijkstra from `t` on $\overleftarrow{G^\downarrow}$), `lazyRPHAST` computes the exact
minimum up-down distance `upDownDist H wPlus u t` for every vertex `u`. -/
theorem lazyRPHAST_eq_upDownDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (t : V) (u : V) :
    lazyRPHAST H wPlus (fun x ↦ staticDist H.downGraph (H.downWeight wPlus) x t) u =
      upDownDist H wPlus u t :=
  lazyRPHAST_eq_iInf_up H wPlus _ u

/-- Corollary: Lazy RPHAST on a valid static CH customization computes exact shortest-path
distances `staticDist G w u t` (`main.tex:323-331`). -/
theorem lazyRPHAST_eq_staticDist {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {w : StaticWeight G} {wPlus : StaticWeight H.aug} (hch : IsValidStaticCH H w wPlus)
    (t u : V) :
    lazyRPHAST H wPlus
        (fun x ↦ staticDist H.revDownGraph (reverseStaticWeight (H.downWeight wPlus)) t x) u =
      staticDist G w u t := by
  have hrev : (fun x ↦ staticDist H.revDownGraph (reverseStaticWeight (H.downWeight wPlus)) t x) =
      (fun x ↦ staticDist H.downGraph (H.downWeight wPlus) x t) :=
    funext fun x ↦ staticDist_reverse H.downGraph (H.downWeight wPlus) x t
  rw [hrev, lazyRPHAST_eq_upDownDist, upDownDist_eq_staticDist hch]

/-- Soundness invariant for a Lazy RPHAST memoization table `M : V → Option ℕ∞`
(`main.tex:307`). -/
@[expose]
def IsValidMemo {V : Type u} (f : V → ℕ∞) (M : V → Option ℕ∞) : Prop :=
  ∀ (v : V) (d : ℕ∞), M v = some d → d = f v

/-- Characterization of `IsValidMemo`. -/
theorem isValidMemo_iff {V : Type u} {f : V → ℕ∞} {M : V → Option ℕ∞} :
    IsValidMemo f M ↔ ∀ (v : V) (d : ℕ∞), M v = some d → d = f v :=
  Iff.rfl

/-- An empty memoization table `fun _ ↦ none` satisfies `IsValidMemo`. -/
theorem isValidMemo_empty {V : Type u} (f : V → ℕ∞) :
    IsValidMemo f (fun _ ↦ none) := by
  intro _ _ h; cases h

/-- Sequential fold over candidate neighbor vertices `xs` threading the memo table `M` through
each recursive upward-neighbor call (`main.tex:313-315`). -/
private noncomputable def foldUpNeighborsMemo {V : Type u} {G : Digraph V}
    (H : CCHTopology G) (wPlus : StaticWeight H.aug) (u : V)
    (recFn : ∀ v : V, H.upGraph.Adj u v → (V → Option ℕ∞) → ℕ∞ × (V → Option ℕ∞)) :
    List V → ℕ∞ → (V → Option ℕ∞) → ℕ∞ × (V → Option ℕ∞)
  | [], acc, M => (acc, M)
  | v :: vs, acc, M => by
    classical
    exact if h : H.upGraph.Adj u v then
      let res := recFn v h M
      foldUpNeighborsMemo H wPlus u recFn vs (min acc ((wPlus h.1 : ℕ∞) + res.1)) res.2
    else
      foldUpNeighborsMemo H wPlus u recFn vs acc M

/-- Explicit memoized Algorithm 1 (`ComputeAndMemoizeDist`, `main.tex:308-318`): threads the
updated memo table `M` across all recursive calls on upward neighbors `uv ∈ E↑` and memoizes `u`. -/
noncomputable def lazyRPHASTMemo {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (H : CCHTopology G) (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞)
    (M : V → Option ℕ∞) (u : V) : ℕ∞ × (V → Option ℕ∞) :=
  match M u with
  | some d => (d, M)
  | none =>
    let res := foldUpNeighborsMemo H wPlus u
      (fun v _ M' ↦ lazyRPHASTMemo H wPlus downDist M' v)
      (Finset.univ : Finset V).toList (downDist u) M
    (res.1, Function.update res.2 u (some res.1))
termination_by H.maxRank - H.rank u
decreasing_by
  have h1 := ‹H.upGraph.Adj u v›.2; have h2 := H.rank_le_maxRank v; omega

private theorem foldUpNeighborsMemo_spec {V : Type u} {G : Digraph V}
    (H : CCHTopology G) (wPlus : StaticWeight H.aug) (f : V → ℕ∞) (u : V)
    (recFn : ∀ v : V, H.upGraph.Adj u v → (V → Option ℕ∞) → ℕ∞ × (V → Option ℕ∞))
    (hrec : ∀ v (h : H.upGraph.Adj u v) M', IsValidMemo f M' →
      (recFn v h M').1 = f v ∧ IsValidMemo f (recFn v h M').2 ∧
      (∀ x d, M' x = some d → (recFn v h M').2 x = some d)) :
    ∀ (xs : List V) (acc : ℕ∞) (M : V → Option ℕ∞), IsValidMemo f M →
      (foldUpNeighborsMemo H wPlus u recFn xs acc M).1 =
        min acc (⨅ v ∈ xs, ⨅ (h : H.upGraph.Adj u v), (wPlus h.1 : ℕ∞) + f v) ∧
      IsValidMemo f (foldUpNeighborsMemo H wPlus u recFn xs acc M).2 ∧
      (∀ x d, M x = some d → (foldUpNeighborsMemo H wPlus u recFn xs acc M).2 x = some d) := by
  intro xs
  induction xs with
  | nil => intro acc M hM; simp [foldUpNeighborsMemo, hM]
  | cons v vs ih =>
    intro acc M hM
    dsimp only [foldUpNeighborsMemo]
    split_ifs with h
    · obtain ⟨hval, hM', hext⟩ := hrec v h M hM
      obtain ⟨ih1, ih2, ih3⟩ := ih (min acc ((wPlus h.1 : ℕ∞) + (recFn v h M).1))
        (recFn v h M).2 hM'
      refine ⟨?_, ih2, fun x d hx ↦ ih3 x d (hext x d hx)⟩
      rw [ih1, hval, min_assoc]
      congr 1
      apply le_antisymm
      · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact le_trans (min_le_left _ _) (le_iInf fun _ ↦ le_rfl)
        · exact le_trans (min_le_right _ _) (iInf_le_of_le y (iInf_le_of_le hy' le_rfl))
      · refine le_min (iInf_le_of_le v (iInf_le_of_le List.mem_cons_self (iInf_le _ h))) ?_
        exact le_iInf fun y ↦ le_iInf fun hy ↦
          iInf_le_of_le y (iInf_le_of_le (List.mem_cons_of_mem _ hy) le_rfl)
    · obtain ⟨ih1, ih2, ih3⟩ := ih acc M hM
      refine ⟨?_, ih2, ih3⟩
      rw [ih1]
      congr 1
      apply le_antisymm
      · refine le_iInf fun y ↦ le_iInf fun hy ↦ le_iInf fun h' ↦ ?_
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact absurd h' h
        · exact iInf_le_of_le y (iInf_le_of_le hy' (iInf_le _ h'))
      · exact le_iInf fun y ↦ le_iInf fun hy ↦
          iInf_le_of_le y (iInf_le_of_le (List.mem_cons_of_mem _ hy) le_rfl)

/-- **Algorithm 1 Memoization Correctness** (`main.tex:305-321`): starting from any valid memo
table `M`, `lazyRPHASTMemo` returns the exact value `lazyRPHAST H wPlus downDist u` and preserves
memo-table soundness (extending `M` across all visited upward neighbors). -/
theorem lazyRPHASTMemo_correct {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (H : CCHTopology G) (wPlus : StaticWeight H.aug) (downDist : V → ℕ∞)
    (M : V → Option ℕ∞) (hM : IsValidMemo (lazyRPHAST H wPlus downDist) M) (u : V) :
    (lazyRPHASTMemo H wPlus downDist M u).1 = lazyRPHAST H wPlus downDist u ∧
      IsValidMemo (lazyRPHAST H wPlus downDist) (lazyRPHASTMemo H wPlus downDist M u).2 := by
  suffices ∀ (k : ℕ) (x : V) (M₀ : V → Option ℕ∞),
      H.maxRank - H.rank x ≤ k →
      IsValidMemo (lazyRPHAST H wPlus downDist) M₀ →
      (lazyRPHASTMemo H wPlus downDist M₀ x).1 = lazyRPHAST H wPlus downDist x ∧
        IsValidMemo (lazyRPHAST H wPlus downDist) (lazyRPHASTMemo H wPlus downDist M₀ x).2 ∧
        (∀ y d, M₀ y = some d → (lazyRPHASTMemo H wPlus downDist M₀ x).2 y = some d) by
    have h := this (H.maxRank - H.rank u) u M le_rfl hM
    exact ⟨h.1, h.2.1⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x M₀ hk hM₀
    rw [lazyRPHASTMemo]
    cases hMx : M₀ x with
    | some d => exact ⟨hM₀ x d hMx, hM₀, fun _ _ hy ↦ hy⟩
    | none =>
      have hrec : ∀ v (h : H.upGraph.Adj x v) M',
          IsValidMemo (lazyRPHAST H wPlus downDist) M' →
          (lazyRPHASTMemo H wPlus downDist M' v).1 = lazyRPHAST H wPlus downDist v ∧
            IsValidMemo (lazyRPHAST H wPlus downDist)
              (lazyRPHASTMemo H wPlus downDist M' v).2 ∧
            (∀ y d, M' y = some d → (lazyRPHASTMemo H wPlus downDist M' v).2 y = some d) := by
        intro v h M' hM'
        have h1 := h.2; have h2 := H.rank_le_maxRank v
        exact ih (H.maxRank - H.rank v) (by omega) v M' le_rfl hM'
      obtain ⟨hf1, hf2, hf3⟩ := foldUpNeighborsMemo_spec H wPlus
        (lazyRPHAST H wPlus downDist) x _ hrec (Finset.univ : Finset V).toList (downDist x) M₀ hM₀
      have hval : (foldUpNeighborsMemo H wPlus x
          (fun v _ M' ↦ lazyRPHASTMemo H wPlus downDist M' v)
          (Finset.univ : Finset V).toList (downDist x) M₀).1 =
          lazyRPHAST H wPlus downDist x := by
        rw [hf1, lazyRPHAST_eq]; congr 1; apply le_antisymm
        · refine le_iInf fun v ↦ iInf_le_of_le v.1 ?_
          exact iInf_le_of_le (Finset.mem_toList.2 (Finset.mem_univ _)) (iInf_le _ v.2)
        · refine le_iInf fun v ↦ le_iInf fun _ ↦ le_iInf fun h ↦ ?_
          exact iInf_le (fun y : {y : V // H.upGraph.Adj x y} ↦
            (wPlus y.2.1 : ℕ∞) + lazyRPHAST H wPlus downDist y.1) ⟨v, h⟩
      refine ⟨hval, ?_, ?_⟩
      · intro v d hv; by_cases hvx : v = x
        · subst hvx; simp only [Function.update_self, Option.some.injEq] at hv
          exact hv.symm.trans hval
        · simp only [Function.update_of_ne hvx] at hv; exact hf2 v d hv
      · intro y d hy; by_cases hyx : y = x
        · subst hyx; rw [hMx] at hy; cases hy
        · simp only [Function.update_of_ne hyx]; exact hf3 y d hy

/-! ### Reverse Lazy RPHAST / AILR (Section 3.2, `main.tex:443-448`) -/

/-- **Reverse Lazy RPHAST** (used by Arrival Interval Lazy RPHAST / AILR, `main.tex:445-448`):
given forward upward distances `upDist` from `s` on $G^\uparrow$, recursively computes
distances from `s` to arbitrary `v` on the DAG $\overleftarrow{G^\downarrow}$. -/
noncomputable def reverseLazyRPHAST {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (upDist : V → ℕ∞) (v : V) : ℕ∞ :=
  min (upDist v)
    (⨅ u : {u : V // H.downGraph.Adj u v},
      reverseLazyRPHAST H wPlus upDist u.1 + (wPlus u.2.1 : ℕ∞))
termination_by H.maxRank - H.rank v
decreasing_by
  have h1 : H.rank v < H.rank u.1 := u.2.2
  have h2 : H.rank u.1 ≤ H.maxRank := H.rank_le_maxRank u.1
  omega

/-- Unfolding equation for `reverseLazyRPHAST`. -/
theorem reverseLazyRPHAST_eq {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (upDist : V → ℕ∞) (v : V) :
    reverseLazyRPHAST H wPlus upDist v =
      min (upDist v)
        (⨅ u : {u : V // H.downGraph.Adj u v},
          reverseLazyRPHAST H wPlus upDist u.1 + (wPlus u.2.1 : ℕ∞)) :=
  reverseLazyRPHAST.eq_1 H wPlus upDist v

/-- `reverseLazyRPHAST` is at most `upDist v`. -/
theorem reverseLazyRPHAST_le_upDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (upDist : V → ℕ∞) (v : V) :
    reverseLazyRPHAST H wPlus upDist v ≤ upDist v := by
  rw [reverseLazyRPHAST_eq H wPlus upDist v]
  exact min_le_left _ _

/-- Downward-edge relaxation inequality for `reverseLazyRPHAST`. -/
theorem reverseLazyRPHAST_le_downEdge {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (upDist : V → ℕ∞) {u v : V} (h : H.downGraph.Adj u v) :
    reverseLazyRPHAST H wPlus upDist v ≤ reverseLazyRPHAST H wPlus upDist u + (wPlus h.1 : ℕ∞) := by
  rw [reverseLazyRPHAST_eq]
  exact le_trans (min_le_right _ _)
    (iInf_le (fun x : {x : V // H.downGraph.Adj x v} ↦
      reverseLazyRPHAST H wPlus upDist x.1 + (wPlus x.2.1 : ℕ∞)) ⟨u, h⟩)

/-- **Reverse Lazy RPHAST / AILR Exactness Theorem** (`main.tex:445-448`):
when `upDist u = staticDist H.upGraph (H.upWeight wPlus) s u`, `reverseLazyRPHAST` computes the
exact minimum up-down distance `upDownDist H wPlus s v` for every vertex `v`. -/
theorem reverseLazyRPHAST_eq_upDownDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (wPlus : StaticWeight H.aug) (s : V) (v : V) :
    reverseLazyRPHAST H wPlus (fun x ↦ staticDist H.upGraph (H.upWeight wPlus) s x) v =
      upDownDist H wPlus s v := by
  let upDist := fun x ↦ staticDist H.upGraph (H.upWeight wPlus) s x
  apply le_antisymm
  · have hwalk : ∀ {a b : V} (p : ArrowWalk H.downGraph.AdjHom a b),
        reverseLazyRPHAST H wPlus upDist b ≤
          reverseLazyRPHAST H wPlus upDist a + (staticWalkWeight (H.downWeight wPlus) p : ℕ∞) := by
      intro a b p
      induction p with
      | nil =>
        change reverseLazyRPHAST H wPlus upDist a ≤
          reverseLazyRPHAST H wPlus upDist a +
            (staticWalkWeight (H.downWeight wPlus) (ArrowWalk.nil (Q := H.downGraph.AdjHom) a) : ℕ∞)
        simp
      | @cons x y p' e ih =>
        calc reverseLazyRPHAST H wPlus upDist y
            ≤ reverseLazyRPHAST H wPlus upDist x + (wPlus e.down.1 : ℕ∞) :=
              reverseLazyRPHAST_le_downEdge H wPlus upDist e.down
          _ ≤ (reverseLazyRPHAST H wPlus upDist a +
                (staticWalkWeight (H.downWeight wPlus) p' : ℕ∞)) +
                (wPlus e.down.1 : ℕ∞) := add_le_add_left ih _
          _ = reverseLazyRPHAST H wPlus upDist a +
                (staticWalkWeight (H.downWeight wPlus) (ArrowWalk.cons p' e) : ℕ∞) := by
              rw [staticWalkWeight_cons, Nat.cast_add, add_assoc]; rfl
    refine le_iInf fun peak ↦ ?_
    cases h₂ : staticDist H.downGraph (H.downWeight wPlus) peak v with
    | top => simp
    | coe d₂ =>
      obtain ⟨pDown, hpDown⟩ := exists_walk_staticDist_eq h₂
      calc reverseLazyRPHAST H wPlus upDist v
          ≤ reverseLazyRPHAST H wPlus upDist peak + (d₂ : ℕ∞) := by
            simpa [hpDown] using hwalk pDown
        _ ≤ upDist peak + (d₂ : ℕ∞) :=
            add_le_add_left (reverseLazyRPHAST_le_upDist H wPlus upDist peak) _
  · suffices ∀ (k : ℕ) (x : V), H.maxRank - H.rank x ≤ k →
        upDownDist H wPlus s x ≤ reverseLazyRPHAST H wPlus upDist x from
      this (H.maxRank - H.rank v) v le_rfl
    intro k
    induction k with
    | zero =>
      intro x hk
      rw [reverseLazyRPHAST_eq]
      refine le_min ?_ ?_
      · calc upDownDist H wPlus s x
            ≤ upDist x + staticDist H.downGraph (H.downWeight wPlus) x x := iInf_le _ x
          _ = upDist x := by simp
      · refine le_iInf fun u ↦ ?_
        have h1 : H.rank x < H.rank u.1 := u.2.2
        have h2 : H.rank u.1 ≤ H.maxRank := H.rank_le_maxRank u.1
        omega
    | succ k ih =>
      intro x hk
      rw [reverseLazyRPHAST_eq]
      refine le_min ?_ ?_
      · calc upDownDist H wPlus s x
            ≤ upDist x + staticDist H.downGraph (H.downWeight wPlus) x x := iInf_le _ x
          _ = upDist x := by simp
      · refine le_iInf fun u ↦ ?_
        have h1 : H.rank x < H.rank u.1 := u.2.2
        have h2 : H.rank u.1 ≤ H.maxRank := H.rank_le_maxRank u.1
        have hih : upDownDist H wPlus s u.1 ≤ reverseLazyRPHAST H wPlus upDist u.1 :=
          ih u.1 (by omega)
        calc upDownDist H wPlus s x
            ≤ upDownDist H wPlus s u.1 + (H.downWeight wPlus u.2 : ℕ∞) := by
              have hud : upDownDist H wPlus s u.1 =
                  ⨅ peak : V, upDist peak + staticDist H.downGraph (H.downWeight wPlus) peak u.1 :=
                rfl
              rw [hud, ENat.iInf_add]
              refine le_iInf fun peak ↦ ?_
              have hdn : staticDist H.downGraph (H.downWeight wPlus) peak x ≤
                  staticDist H.downGraph (H.downWeight wPlus) peak u.1 +
                    (H.downWeight wPlus u.2 : ℕ∞) := by
                have hrev := staticDist_le_edge_add (t := peak)
                  (reverseStaticWeight (H.downWeight wPlus)) (u := x) (v := u.1) u.2
                rw [staticDist_reverse, staticDist_reverse] at hrev
                simpa [add_comm] using hrev
              calc upDownDist H wPlus s x
                  ≤ upDist peak + staticDist H.downGraph (H.downWeight wPlus) peak x :=
                    iInf_le _ peak
                _ ≤ upDist peak +
                      (staticDist H.downGraph (H.downWeight wPlus) peak u.1 +
                        (H.downWeight wPlus u.2 : ℕ∞)) :=
                    add_le_add_right hdn _
                _ = (upDist peak + staticDist H.downGraph (H.downWeight wPlus) peak u.1) +
                      (H.downWeight wPlus u.2 : ℕ∞) := (add_assoc _ _ _).symm
          _ ≤ reverseLazyRPHAST H wPlus upDist u.1 + (wPlus u.2.1 : ℕ∞) := by
              rw [H.downWeight_apply]
              exact add_le_add_left hih _

/-! ### Appendix C.1: Perfect Customization and Reduced Augmented Graph $G^*$ -/

/-- Subgraph of `H.aug` retaining only edges satisfying predicate `keep` (reduced augmented
graph $G^* = (V, E^*)$, `main.tex:972`). -/
@[expose]
def reducedAugGraph {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) : Digraph V where
  Adj u v := ∃ h : H.aug.Adj u v, keep h

/-- Upward subgraph of the reduced augmented graph $G^*$. -/
@[expose]
def reducedUpGraph {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) : Digraph V where
  Adj u v := ∃ h : H.upGraph.Adj u v, keep h.1

/-- Downward subgraph of the reduced augmented graph $G^*$. -/
@[expose]
def reducedDownGraph {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) : Digraph V where
  Adj u v := ∃ h : H.downGraph.Adj u v, keep h.1

/-- Restriction of a static weight `wPlus` on `H.aug` to `reducedUpGraph H keep`. -/
def reducedUpWeight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug) :
    StaticWeight (reducedUpGraph H keep) :=
  fun _ _ h ↦ wPlus h.1.1

/-- Restriction of a static weight `wPlus` on `H.aug` to `reducedDownGraph H keep`. -/
def reducedDownWeight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug) :
    StaticWeight (reducedDownGraph H keep) :=
  fun _ _ h ↦ wPlus h.1.1

/-- Minimum up-down path distance in the reduced augmented graph $G^*$ (`main.tex:972`). -/
noncomputable def reducedUpDownDist {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug) (s t : V) : ℕ∞ :=
  ⨅ peak : V,
    staticDist (reducedUpGraph H keep) (reducedUpWeight H keep wPlus) s peak +
      staticDist (reducedDownGraph H keep) (reducedDownWeight H keep wPlus) peak t

/-- Lift a walk in `reducedUpGraph` back to `H.upGraph` preserving weight. -/
private def unreduceUpWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) {s : V} :
    ∀ {t : V}, ArrowWalk (reducedUpGraph H keep).AdjHom s t → ArrowWalk H.upGraph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := H.upGraph.AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      ArrowWalk.cons (unreduceUpWalk H keep p) ⟨e.down.1⟩

private theorem staticWalkWeight_unreduceUpWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk (reducedUpGraph H keep).AdjHom s t) :
    staticWalkWeight (H.upWeight wPlus) (unreduceUpWalk H keep p) =
      staticWalkWeight (reducedUpWeight H keep wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight (H.upWeight wPlus) (ArrowWalk.nil (Q := H.upGraph.AdjHom) s) =
      staticWalkWeight (reducedUpWeight H keep wPlus) (ArrowWalk.nil (Q := _) s)
    simp
  | cons p e ih =>
    change staticWalkWeight (H.upWeight wPlus)
        (ArrowWalk.cons (unreduceUpWalk H keep p) ⟨e.down.1⟩) =
      staticWalkWeight (reducedUpWeight H keep wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih]
    rfl

private def unreduceDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) {s : V} :
    ∀ {t : V}, ArrowWalk (reducedDownGraph H keep).AdjHom s t → ArrowWalk H.downGraph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil (Q := H.downGraph.AdjHom) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e =>
      ArrowWalk.cons (unreduceDownWalk H keep p) ⟨e.down.1⟩

private theorem staticWalkWeight_unreduceDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk (reducedDownGraph H keep).AdjHom s t) :
    staticWalkWeight (H.downWeight wPlus) (unreduceDownWalk H keep p) =
      staticWalkWeight (reducedDownWeight H keep wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight (H.downWeight wPlus) (ArrowWalk.nil (Q := H.downGraph.AdjHom) s) =
      staticWalkWeight (reducedDownWeight H keep wPlus) (ArrowWalk.nil (Q := _) s)
    simp
  | cons p e ih =>
    change staticWalkWeight (H.downWeight wPlus)
        (ArrowWalk.cons (unreduceDownWalk H keep p) ⟨e.down.1⟩) =
      staticWalkWeight (reducedDownWeight H keep wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih]
    rfl

/-- Deleting edges can only increase up-down distances (`upDownDist ≤ reducedUpDownDist`). -/
theorem upDownDist_le_reducedUpDownDist {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug) (s t : V) :
    upDownDist H wPlus s t ≤ reducedUpDownDist H keep wPlus s t := by
  refine le_iInf fun peak ↦ le_trans (iInf_le _ peak) (add_le_add ?_ ?_)
  · rw [le_staticDist_iff]
    intro p
    rw [← staticWalkWeight_unreduceUpWalk H keep wPlus p]
    exact staticDist_le_walkWeight _ _
  · rw [le_staticDist_iff]
    intro p
    rw [← staticWalkWeight_unreduceDownWalk H keep wPlus p]
    exact staticDist_le_walkWeight _ _

/-- Every edge `a → b` appearing in a `ShortcutRefines` walk of a prefix-optimal walk `p`
covers a shortest lower-internal subpath from `a` to `b` at the optimal arrival time `α_a`,
so `tdDistLower G w H.rank a b α_a ≤ tdDist G w a b α_a`. -/
theorem shortcutRefines_edges_tight_of_prefixOptimal {V : Type u} {G : Digraph V}
    {aug : Digraph V} {rank : V → ℕ} {w : TDWeight G} {s t : V} {τ : ℤ}
    {p : ArrowWalk G.AdjHom s t} {q : ArrowWalk aug.AdjHom s t}
    (hp : IsPrefixOptimal w τ p) (href : ShortcutRefines aug rank s p q) :
    ∀ a ∈ ArrowWalk.arrows q, ∃ α : ℤ,
      tdDistLower G w rank a.1 a.2.1 α ≤ tdDist G w a.1 a.2.1 α := by
  induction href with
  | nil =>
    intro a ha
    simp at ha
  | @cons u v p₁ r q₁ e _ hr ih =>
    intro a ha
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha₁ | rfl
    · exact ih hp.of_comp_left a ha₁
    · refine ⟨arrivalTime w p₁ τ, ?_⟩
      rw [hp.suffix_travelTime_eq]
      exact tdDistLower_le_travelTime w r hr (arrivalTime w p₁ τ)

/-- Restrict a walk `p` in `H.upGraph` to `reducedUpGraph H keep` when all its edges satisfy
`keep`. -/
private def restrictUpWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) {s : V} :
    ∀ {t : V} (p : ArrowWalk H.upGraph.AdjHom s t),
      (∀ a ∈ ArrowWalk.arrows p, keep a.2.2.down.1) →
      ArrowWalk (reducedUpGraph H keep).AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s), _ => ArrowWalk.nil (Q := _) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e, hk =>
      ArrowWalk.cons
        (restrictUpWalk H keep p fun a ha ↦
          hk a (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))
        ⟨⟨e.down, hk ⟨_, _, e⟩ (by
          rw [ArrowWalk.arrows_cons]
          exact List.mem_append_right _ (List.mem_singleton_self _))⟩⟩

private theorem staticWalkWeight_restrictUpWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk H.upGraph.AdjHom s t)
    (hk : ∀ a ∈ ArrowWalk.arrows p, keep a.2.2.down.1) :
    staticWalkWeight (reducedUpWeight H keep wPlus) (restrictUpWalk H keep p hk) =
      staticWalkWeight (H.upWeight wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight (reducedUpWeight H keep wPlus) (ArrowWalk.nil (Q := _) s) =
      staticWalkWeight (H.upWeight wPlus) (ArrowWalk.nil (Q := H.upGraph.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight (reducedUpWeight H keep wPlus) (ArrowWalk.cons _ _) =
      staticWalkWeight (H.upWeight wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih]
    rfl

private def restrictDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) {s : V} :
    ∀ {t : V} (p : ArrowWalk H.downGraph.AdjHom s t),
      (∀ a ∈ ArrowWalk.arrows p, keep a.2.2.down.1) →
      ArrowWalk (reducedDownGraph H keep).AdjHom s t
  | _, @Quiver.Path.nil _ .(_) .(s), _ => ArrowWalk.nil (Q := _) s
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e, hk =>
      ArrowWalk.cons
        (restrictDownWalk H keep p fun a ha ↦
          hk a (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))
        ⟨⟨e.down, hk ⟨_, _, e⟩ (by
          rw [ArrowWalk.arrows_cons]
          exact List.mem_append_right _ (List.mem_singleton_self _))⟩⟩

private theorem staticWalkWeight_restrictDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) (wPlus : StaticWeight H.aug)
    {s t : V} (p : ArrowWalk H.downGraph.AdjHom s t)
    (hk : ∀ a ∈ ArrowWalk.arrows p, keep a.2.2.down.1) :
    staticWalkWeight (reducedDownWeight H keep wPlus) (restrictDownWalk H keep p hk) =
      staticWalkWeight (H.downWeight wPlus) p := by
  induction p with
  | nil =>
    change staticWalkWeight (reducedDownWeight H keep wPlus) (ArrowWalk.nil (Q := _) s) =
      staticWalkWeight (H.downWeight wPlus) (ArrowWalk.nil (Q := H.downGraph.AdjHom) s)
    simp
  | cons p e ih =>
    change staticWalkWeight (reducedDownWeight H keep wPlus) (ArrowWalk.cons _ _) =
      staticWalkWeight (H.downWeight wPlus) (ArrowWalk.cons p e)
    rw [staticWalkWeight_cons, staticWalkWeight_cons, ih]
    rfl

private theorem mem_arrows_liftUpWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (p : ArrowWalk H.upGraph.AdjHom s t)
    {a : Σ x y, H.upGraph.AdjHom x y} (ha : a ∈ ArrowWalk.arrows p) :
    (⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩ : Σ x y, H.aug.AdjHom x y) ∈
      ArrowWalk.arrows (H.liftUpWalk p) := by
  induction p with
  | nil => simp at ha
  | cons p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    change _ ∈ ArrowWalk.arrows (ArrowWalk.cons (H.liftUpWalk p) ⟨e.down.1⟩)
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rcases ha with ha | rfl
    · exact Or.inl (ih ha)
    · exact Or.inr rfl

private theorem mem_arrows_liftDownWalk {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {s t : V} (p : ArrowWalk H.downGraph.AdjHom s t)
    {a : Σ x y, H.downGraph.AdjHom x y} (ha : a ∈ ArrowWalk.arrows p) :
    (⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩ : Σ x y, H.aug.AdjHom x y) ∈
      ArrowWalk.arrows (H.liftDownWalk p) := by
  induction p with
  | nil => simp at ha
  | cons p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    change _ ∈ ArrowWalk.arrows (ArrowWalk.cons (H.liftDownWalk p) ⟨e.down.1⟩)
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rcases ha with ha | rfl
    · exact Or.inl (ih ha)
    · exact Or.inr rfl

/-- **Theorem (Time-Dependent Perfect Customization Edge Removal, Appendix C.1,
`main.tex:977, 991`)**:
For a time-dependent digraph `(G, w)`, removing any edge `uv ∈ E⁺` where
`upperStar(uv) < lowerPlus(uv)` (with `tdDist G w u v τ ≤ upperStar(uv)` and
`lowerPlus(uv) ≤ tdDistLower G w H.rank u v τ` for all `τ`) never removes ANY edge used by the
up-down shortcut refinement of ANY prefix-optimal simple walk `p` in `(G, w)`. -/
theorem td_perfect_customization_preserves_refinement {V : Type u} {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G}
    {upperStar lowerPlus : ∀ ⦃u v : V⦄, H.aug.Adj u v → ℕ∞}
    (hupper : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), tdDist G w u v τ ≤ upperStar h)
    (hlower : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), lowerPlus h ≤ tdDistLower G w H.rank u v τ)
    {s t : V} {τ : ℤ} {p : ArrowWalk G.AdjHom s t} {q : ArrowWalk H.aug.AdjHom s t}
    (hp : IsPrefixOptimal w τ p) (href : ShortcutRefines H.aug H.rank s p q) :
    ∀ a ∈ ArrowWalk.arrows q, ¬ (upperStar a.2.2.down < lowerPlus a.2.2.down) := by
  intro a ha hlt
  obtain ⟨α, hα⟩ := shortcutRefines_edges_tight_of_prefixOptimal hp href a ha
  have hle : lowerPlus a.2.2.down ≤ upperStar a.2.2.down :=
    le_trans (hlower a.2.2.down α) (le_trans hα (hupper a.2.2.down α))
  exact not_lt_of_ge hle hlt

/-- **Theorem (Static Perfect Customization Edge Removal, Appendix C.1, `main.tex:971-972`,
citing Dibbelt–Strasser–Wagner 2016)**:
removing all edges `uv ∈ E⁺` with `w*(uv) < wPlus(uv)` preserves exact up-down shortest distances
`reducedUpDownDist H keep wPlus s t = staticDist G w s t` for all `s, t ∈ V`. -/
theorem static_perfect_customization_exact {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : StaticWeight G} {wPlus : StaticWeight H.aug} (hch : IsValidStaticCH H w wPlus)
    {keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop}
    (hkeep : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), ¬ (staticDist G w u v < (wPlus h : ℕ∞)) → keep h)
    (s t : V) :
    reducedUpDownDist H keep wPlus s t = staticDist G w s t := by
  apply le_antisymm
  · cases hd : staticDist G w s t with
    | top => exact le_top
    | coe d =>
      have htd : tdDist G (staticToTD w) s t 0 = d := by rw [tdDist_staticToTD]; exact hd
      obtain ⟨p, hpPath, hpOpt, hpTime⟩ :=
        exists_simple_prefixOptimal_walk (isFIFO_staticToTD G w) htd
      rw [travelTime_staticToTD] at hpTime
      obtain ⟨peak, pUp, pDown, href⟩ := exists_upDown_shortcutRefines H p hpPath
      have hsurvive :
          ∀ a ∈ ArrowWalk.arrows (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown)),
            keep a.2.2.down := by
        intro a ha
        apply hkeep a.2.2.down
        have hnot := td_perfect_customization_preserves_refinement
          (upperStar := fun u v _ ↦ staticDist G w u v)
          (lowerPlus := fun _ _ h ↦ (wPlus h : ℕ∞))
          (fun _ _ _ τ ↦ by rw [tdDist_staticToTD])
          (fun _ _ h τ ↦ by
            have h1 := (hch h).2
            simpa [tdDistLower, staticDistLower, travelTime_staticToTD] using h1)
          hpOpt href a ha
        exact hnot
      have hkUp : ∀ a ∈ ArrowWalk.arrows pUp, keep a.2.2.down.1 := fun a ha ↦
        hsurvive ⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩
          (by
            rw [ArrowWalk.arrows_comp]
            exact List.mem_append_left _ (mem_arrows_liftUpWalk H pUp ha))
      have hkDown : ∀ a ∈ ArrowWalk.arrows pDown, keep a.2.2.down.1 := fun a ha ↦
        hsurvive ⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩
          (by
            rw [ArrowWalk.arrows_comp]
            exact List.mem_append_right _ (mem_arrows_liftDownWalk H pDown ha))
      have hle := staticWalkWeight_le_of_shortcutRefines (fun _ _ h ↦ (hch h).2) href
      rw [staticWalkWeight_comp, H.staticWalkWeight_liftUpWalk, H.staticWalkWeight_liftDownWalk,
        hpTime] at hle
      calc reducedUpDownDist H keep wPlus s t
          ≤ staticDist (reducedUpGraph H keep) (reducedUpWeight H keep wPlus) s peak +
              staticDist (reducedDownGraph H keep) (reducedDownWeight H keep wPlus) peak t :=
            iInf_le _ peak
        _ ≤ (staticWalkWeight (reducedUpWeight H keep wPlus)
              (restrictUpWalk H keep pUp hkUp) : ℕ∞) +
            (staticWalkWeight (reducedDownWeight H keep wPlus)
              (restrictDownWalk H keep pDown hkDown) : ℕ∞) :=
            add_le_add (staticDist_le_walkWeight _ _) (staticDist_le_walkWeight _ _)
        _ = ((staticWalkWeight (H.upWeight wPlus) pUp +
              staticWalkWeight (H.downWeight wPlus) pDown : ℕ) : ℕ∞) := by
            rw [staticWalkWeight_restrictUpWalk, staticWalkWeight_restrictDownWalk, Nat.cast_add]
        _ ≤ (d : ℕ∞) := ENat.natCast_le_natCast.2 hle
  · rw [← upDownDist_eq_staticDist hch]
    exact upDownDist_le_reducedUpDownDist H keep wPlus s t

/-- **Theorem (Shared-Topology MMP Perfect Customization, Appendix C.1, `main.tex:980-985`)**:
removing only edges `uv ∈ E⁺` where `cMax*(uv) < lFull⁺(uv)` (with `l ≤ cMax` and
`lFull⁺ ≤ l⁺`) preserves exact up-down shortest distances for EVERY interval lower-bound
weight function `l` simultaneously on the single reduced topology $G^*$. -/
theorem mmp_perfect_customization_exact {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {cMax l : StaticWeight G} {lFullPlus lPlus : StaticWeight H.aug}
    (hl_le : ∀ ⦃u v : V⦄ (h : G.Adj u v), l h ≤ cMax h)
    (hlFull_le : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), lFullPlus h ≤ lPlus h)
    (hch : IsValidStaticCH H l lPlus) (s t : V) :
    reducedUpDownDist H (fun u v h ↦ ¬ (staticDist G cMax u v < (lFullPlus h : ℕ∞))) lPlus s t =
      staticDist G l s t := by
  refine static_perfect_customization_exact hch ?_ s t
  intro u v h hnot hlt
  have h1 : staticDist G l u v ≤ staticDist G cMax u v := staticDist_mono_weight hl_le u v
  have h2 : (lFullPlus h : ℕ∞) ≤ (lPlus h : ℕ∞) := ENat.natCast_le_natCast.2 (hlFull_le h)
  exact hnot (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))

/-- **Reduced-Graph Up-Down Bound for Time-Dependent Walks** (used by reduced-graph IMP & AILR,
Appendix C.1 `main.tex:988-991`): if `p` is a prefix-optimal simple walk in `(G, w)` and
`keep` retains all edges `uv` with `¬ (upperStar(uv) < lowerPlus(uv))`, then `reducedUpDownDist`
with any edge weight `wEdge` upper-bounded by the covered subpaths of `p` is at most
`travelTime w p τ`. -/
theorem reducedUpDownDist_le_travelTime_of_prefixOptimal {V : Type u} {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G}
    {upperStar lowerPlus : ∀ ⦃u v : V⦄, H.aug.Adj u v → ℕ∞}
    (hupper : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), tdDist G w u v τ ≤ upperStar h)
    (hlower : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), lowerPlus h ≤ tdDistLower G w H.rank u v τ)
    {keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop}
    (hkeep : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), ¬ (upperStar h < lowerPlus h) → keep h)
    {wEdge : StaticWeight H.aug} {s t : V} {τ : ℤ}
    {p : ArrowWalk G.AdjHom s t} (hpPath : ArrowWalk.IsPath p) (hpOpt : IsPrefixOptimal w τ p)
    (hbound : ∀ {u v : V} (p₁ : ArrowWalk G.AdjHom s u) (r : ArrowWalk G.AdjHom u v)
      (p₂ : ArrowWalk G.AdjHom v t) (h : H.aug.Adj u v),
      ArrowWalk.comp (ArrowWalk.comp p₁ r) p₂ = p →
      HasLowerInternal H.rank u v r →
      wEdge h ≤ travelTime w r (arrivalTime w p₁ τ)) :
    reducedUpDownDist H keep wEdge s t ≤ (travelTime w p τ : ℕ∞) := by
  obtain ⟨peak, pUp, pDown, href⟩ := exists_upDown_shortcutRefines H p hpPath
  have hsurvive :
      ∀ a ∈ ArrowWalk.arrows (ArrowWalk.comp (H.liftUpWalk pUp) (H.liftDownWalk pDown)),
        keep a.2.2.down := fun a ha ↦
    hkeep a.2.2.down
      (td_perfect_customization_preserves_refinement hupper hlower hpOpt href a ha)
  have hkUp : ∀ a ∈ ArrowWalk.arrows pUp, keep a.2.2.down.1 := fun a ha ↦
    hsurvive ⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩
      (by rw [ArrowWalk.arrows_comp]; exact List.mem_append_left _ (mem_arrows_liftUpWalk H pUp ha))
  have hkDown : ∀ a ∈ ArrowWalk.arrows pDown, keep a.2.2.down.1 := fun a ha ↦
    hsurvive ⟨a.1, a.2.1, ⟨a.2.2.down.1⟩⟩
      (by rw [ArrowWalk.arrows_comp]
          exact List.mem_append_right _ (mem_arrows_liftDownWalk H pDown ha))
  have hle := staticWalkWeight_le_travelTime_of_shortcutRefines href hbound
  rw [staticWalkWeight_comp, H.staticWalkWeight_liftUpWalk, H.staticWalkWeight_liftDownWalk] at hle
  calc reducedUpDownDist H keep wEdge s t
      ≤ staticDist (reducedUpGraph H keep) (reducedUpWeight H keep wEdge) s peak +
          staticDist (reducedDownGraph H keep) (reducedDownWeight H keep wEdge) peak t :=
        iInf_le _ peak
    _ ≤ (staticWalkWeight (reducedUpWeight H keep wEdge) (restrictUpWalk H keep pUp hkUp) : ℕ∞) +
          (staticWalkWeight (reducedDownWeight H keep wEdge)
            (restrictDownWalk H keep pDown hkDown) : ℕ∞) :=
        add_le_add (staticDist_le_walkWeight _ _) (staticDist_le_walkWeight _ _)
    _ = ((staticWalkWeight (H.upWeight wEdge) pUp +
          staticWalkWeight (H.downWeight wEdge) pDown : ℕ) : ℕ∞) := by
        rw [staticWalkWeight_restrictUpWalk, staticWalkWeight_restrictDownWalk, Nat.cast_add]
    _ ≤ (travelTime w p τ : ℕ∞) := ENat.natCast_le_natCast.2 hle

/-- Monotonicity of `reducedUpDownDist` in the shortcut weight function. -/
theorem reducedUpDownDist_mono_weight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (keep : ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop) {w₁ w₂ : StaticWeight H.aug}
    (hle : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), w₁ h ≤ w₂ h) (s t : V) :
    reducedUpDownDist H keep w₁ s t ≤ reducedUpDownDist H keep w₂ s t := by
  refine le_iInf fun peak ↦ le_trans (iInf_le _ peak) (add_le_add ?_ ?_)
  · exact staticDist_mono_weight (G := reducedUpGraph H keep) (fun _ _ h ↦ hle h.1.1) s peak
  · exact staticDist_mono_weight (G := reducedDownGraph H keep) (fun _ _ h ↦ hle h.1.1) peak t

/-- **Full-Graph Up-Down Bound for Time-Dependent Walks** (used by IMP & AILR on $G^+$):
if `p` is a simple walk in `(G, w)` and `wEdge` upper-bounds the travel time along every
lower-internal subpath covered by `H`, then `upDownDist H wEdge s t ≤ travelTime w p τ`. -/
theorem upDownDist_le_travelTime_of_simple {V : Type u} {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} {wEdge : StaticWeight H.aug}
    {s t : V} {τ : ℤ} {p : ArrowWalk G.AdjHom s t} (hpPath : ArrowWalk.IsPath p)
    (hbound : ∀ {u v : V} (p₁ : ArrowWalk G.AdjHom s u) (r : ArrowWalk G.AdjHom u v)
      (p₂ : ArrowWalk G.AdjHom v t) (h : H.aug.Adj u v),
      ArrowWalk.comp (ArrowWalk.comp p₁ r) p₂ = p →
      HasLowerInternal H.rank u v r →
      wEdge h ≤ travelTime w r (arrivalTime w p₁ τ)) :
    upDownDist H wEdge s t ≤ (travelTime w p τ : ℕ∞) := by
  obtain ⟨peak, pUp, pDown, href⟩ := exists_upDown_shortcutRefines H p hpPath
  have hle := staticWalkWeight_le_travelTime_of_shortcutRefines href hbound
  rw [staticWalkWeight_comp, H.staticWalkWeight_liftUpWalk, H.staticWalkWeight_liftDownWalk] at hle
  calc upDownDist H wEdge s t
      ≤ (staticWalkWeight (H.upWeight wEdge) pUp : ℕ∞) +
          (staticWalkWeight (H.downWeight wEdge) pDown : ℕ∞) :=
        upDownDist_le_add H wEdge pUp pDown
    _ = ((staticWalkWeight (H.upWeight wEdge) pUp +
          staticWalkWeight (H.downWeight wEdge) pDown : ℕ) : ℕ∞) := by rw [Nat.cast_add]
    _ ≤ (travelTime w p τ : ℕ∞) := ENat.natCast_le_natCast.2 hle

end Papers.arxiv_2207_00381
