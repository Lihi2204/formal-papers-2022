module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_75.Defs
public import Papers.lipics_mfcs_2022_75.PresheafGames
public import Papers.lipics_mfcs_2022_75.CohomologyAlgorithms
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Cohomological `k`-Weisfeiler–Leman Decides the CFI Property (Section 5.2)

Formalization of Section 5.2 of Adam Ó Conghaile,
*Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main definitions

* `Papers.«lipics-mfcs-2022-75».CFIRel` and `Papers.«lipics-mfcs-2022-75».cfiLanguage`: the fixed
  arity-`2` relational signature (`preord`, `cyc`, `inc`) of the `ℤ_q`-CFI structures, independent
  of `q` and the base graph `G`.
* `Papers.«lipics-mfcs-2022-75».CFIEdge`, `Papers.«lipics-mfcs-2022-75».CFIVertex`,
  `Papers.«lipics-mfcs-2022-75».CFIStruct`: the `ℤ_q`-CFI relational structure `CFI_q(G, g)`
  for a finite linearly ordered simple graph `(G, <)` and edge labeling `g : CFIEdge G → ZMod q`.
* `Papers.«lipics-mfcs-2022-75».HasCFIProperty`: the CFI property `∑ e, g e = 0`.

## Main results

* `Papers.«lipics-mfcs-2022-75».nonempty_equiv_cfiStruct_iff_sum_eq` (Fact 9): for any connected
  finite linearly ordered simple graph `G`, any `q ≥ 1`, and `g, h : CFIEdge G → ZMod q`,
  `CFI_q(G, g) ≅ CFI_q(G, h) ↔ ∑ e, g e = ∑ e, h e`.
* `Papers.«lipics-mfcs-2022-75».fact9_disconnected_counterexample`: sharpness witness showing
  that connectedness is necessary for the `←` direction of Fact 9.
* `Papers.«lipics-mfcs-2022-75».cohomKWLEquiv_cfiStruct_iff_iso` and
  `Papers.«lipics-mfcs-2022-75».exists_k_cohomKWLEquiv_cfiStruct_iff_iso` (Theorem 12): at fixed
  `k = 2` (and every `k ≥ 2`), for any `q ≥ 1`, ordered graph `G`, and `g, h`,
  `CFI_q(G, g) ≡_k^ℤ CFI_q(G, h) ↔ CFI_q(G, g) ≅ CFI_q(G, h)`.
* `Papers.«lipics-mfcs-2022-75».hasCFIProperty_of_cohomKWLEquiv`: closure of the CFI property
  under `≡_2^ℤ` (Section 5.2 corollary, including `q = 2^m`).
-/

public section

universe w

open FirstOrder Language

namespace Papers.lipics_mfcs_2022_75

/-! ### Fixed arity-`2` CFI signature and `ℤ_q`-CFI structures (Section 5.2) -/

/-- Binary relation symbols for the `ℤ_q`-CFI structure `CFI_q(G, g)` (Section 5.2):
* `preord`: total preorder ordering the vertex and edge gadgets;
* `cyc`: cyclic successor `x ↦ x + 1` on each edge gadget `e × ZMod q`;
* `inc`: incidence relation between vertex-gadget elements and edge-gadget elements. -/
inductive CFIRel : Type
  | preord
  | cyc
  | inc
  deriving DecidableEq

/-- The fixed arity-`2` relational signature of `ℤ_q`-CFI structures (independent of `q`, `G`). -/
@[expose]
def cfiLanguage : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => CFIRel
    | _ => PEmpty

instance : cfiLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

theorem cfiLanguage_hasArityLE : HasArityLE cfiLanguage 2 := by
  rw [hasArityLE_iff]
  intro n R
  match n with
  | 2 => exact le_rfl
  | 0 | 1 | _ + 3 => exact PEmpty.elim R

instance : Finite CFIRel := by
  refine Finite.of_surjective (fun i : Fin 3 ↦
    match i.1 with
    | 0 => CFIRel.preord
    | 1 => CFIRel.cyc
    | _ => CFIRel.inc) ?_
  intro r
  cases r with
  | preord => exact ⟨0, rfl⟩
  | cyc => exact ⟨1, rfl⟩
  | inc => exact ⟨2, rfl⟩

instance : Finite (Σ n, cfiLanguage.Relations n) := by
  refine Finite.of_surjective (fun r : CFIRel ↦ (⟨2, r⟩ : Σ n, cfiLanguage.Relations n)) ?_
  rintro ⟨n, R⟩
  match n with
  | 2 => exact ⟨R, rfl⟩
  | 0 | 1 | _ + 3 => exact PEmpty.elim R

/-- Canonical ordered edge type of a linearly ordered simple graph `(G, <)`: pairs `(u, v)` with
`u < v` and `G.Adj u v`. -/
abbrev CFIEdge {V : Type w} [LinearOrder V] (G : SimpleGraph V) : Type w :=
  { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }

/-- Construct a `CFIEdge G` from any adjacent pair `u, v` by ordering the endpoints. -/
def mkCFIEdge {V : Type w} [LinearOrder V] {G : SimpleGraph V} (u v : V) (h : G.Adj u v) :
    CFIEdge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩

theorem mkCFIEdge_symm {V : Type w} [LinearOrder V] {G : SimpleGraph V} (u v : V)
    (h : G.Adj u v) : mkCFIEdge u v h = mkCFIEdge v u h.symm := by
  unfold mkCFIEdge
  by_cases h1 : u < v
  · have h2 : ¬ v < u := not_lt_of_gt h1
    simp [h1, h2]
  · have h2 : v < u := lt_of_le_of_ne (le_of_not_gt h1) (G.ne_of_adj h).symm
    simp [h1, h2]

theorem mkCFIEdge_endpoints {V : Type w} [LinearOrder V] {G : SimpleGraph V} (u v : V)
    (h : G.Adj u v) :
    ((mkCFIEdge u v h).1.1 = u ∧ (mkCFIEdge u v h).1.2 = v) ∨
      ((mkCFIEdge u v h).1.1 = v ∧ (mkCFIEdge u v h).1.2 = u) := by
  unfold mkCFIEdge
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Canonical equivalence between `CFIEdge G` and Mathlib's `G.edgeSet`. -/
noncomputable def cfiEdgeEquivEdgeSet {V : Type w} [LinearOrder V] (G : SimpleGraph V) :
    CFIEdge G ≃ G.edgeSet where
  toFun e := ⟨s(e.1.1, e.1.2), e.2.2⟩
  invFun e :=
    ⟨(Quot.out e.1).1 |> fun _ ↦
      if h : (Quot.out e.1).1 < (Quot.out e.1).2 then (Quot.out e.1)
      else ((Quot.out e.1).2, (Quot.out e.1).1), by
      have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
        have hmem : s((Quot.out e.1).1, (Quot.out e.1).2) ∈ G.edgeSet := by
          have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
          rw [hq]
          exact e.2
        exact hmem
      split_ifs with h
      · exact ⟨h, hadj⟩
      · exact ⟨lt_of_le_of_ne (le_of_not_gt h) (G.ne_of_adj hadj).symm, hadj.symm⟩⟩
  left_inv e := by
    apply Subtype.ext
    have hq : s((Quot.out s(e.1.1, e.1.2)).1, (Quot.out s(e.1.1, e.1.2)).2) = s(e.1.1, e.1.2) :=
      Quot.out_eq s(e.1.1, e.1.2)
    rw [Sym2.eq_iff] at hq
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : (Quot.out s(e.1.1, e.1.2)).1 < (Quot.out s(e.1.1, e.1.2)).2 := by
        rw [h1, h2]; exact e.2.1
      simp only [hlt, ↓reduceDIte]
      exact Prod.ext h1 h2
    · have hnlt : ¬ (Quot.out s(e.1.1, e.1.2)).1 < (Quot.out s(e.1.1, e.1.2)).2 := by
        rw [h1, h2]; exact not_lt_of_gt e.2.1
      simp only [hnlt, ↓reduceDIte]
      exact Prod.ext h2 h1
  right_inv e := by
    apply Subtype.ext
    dsimp only
    split_ifs
    · exact Quot.out_eq e.1
    · rw [Sym2.eq_swap]
      exact Quot.out_eq e.1

/-- The finset of edges of `G` incident to a vertex `v`. -/
def incidentEdges {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset (CFIEdge G) :=
  Finset.univ.filter fun e ↦ e.1.1 = v ∨ e.1.2 = v

theorem mem_incidentEdges_iff {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {e : CFIEdge G} :
    e ∈ incidentEdges G v ↔ e.1.1 = v ∨ e.1.2 = v := by
  simp [incidentEdges]

theorem mem_incidentEdges_lo {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : CFIEdge G) : e ∈ incidentEdges G e.1.1 :=
  mem_incidentEdges_iff.2 (Or.inl rfl)

theorem mem_incidentEdges_hi {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : CFIEdge G) : e ∈ incidentEdges G e.1.2 :=
  mem_incidentEdges_iff.2 (Or.inr rfl)

/-- Elements of the `ℤ_q`-CFI structure `CFI_q(G, g)` (Section 5.2):
* `vertex v a ha`: for each vertex `v ∈ V`, a zero-sum tuple `a : incidentEdges G v → ZMod q`;
* `edge e c`: for each edge `e ∈ E(G)`, a residue `c : ZMod q`. -/
inductive CFIVertex {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) : Type w
  | vertex (v : V) (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
      (ha : ∑ e, a e = 0)
  | edge (e : CFIEdge G) (c : ZMod q)

/-- Canonical zero element in the vertex gadget of `v`. -/
def zeroVertex {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (v : V) : CFIVertex G q :=
  .vertex v (fun _ ↦ 0) (by simp)

/-- Finiteness of `CFIVertex G q` for `[NeZero q]`. -/
noncomputable instance {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] : Fintype (CFIVertex G q) := by
  classical
  refine Fintype.ofEquiv
    ((Σ v : V, { a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q // ∑ e, a e = 0 }) ⊕
      (CFIEdge G × ZMod q))
    { toFun := fun
        | Sum.inl ⟨v, a, ha⟩ => .vertex v a ha
        | Sum.inr ⟨e, c⟩ => .edge e c
      invFun := fun
        | .vertex v a ha => Sum.inl ⟨v, a, ha⟩
        | .edge e c => Sum.inr ⟨e, c⟩
      left_inv := fun x ↦ by rcases x with ⟨v, a, ha⟩ | ⟨e, c⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- The block index of a CFI element: `Sum.inl v` for vertex gadgets and `Sum.inr e` for edge
gadgets. -/
def cfiBlock {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} : CFIVertex G q → V ⊕ CFIEdge G
  | .vertex v _ _ => Sum.inl v
  | .edge e _ => Sum.inr e

@[simp]
theorem cfiBlock_vertex {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (v : V)
    (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q) (ha : ∑ e, a e = 0) :
    cfiBlock (CFIVertex.vertex v a ha) = Sum.inl v := by rfl

@[simp]
theorem cfiBlock_edge {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (e : CFIEdge G) (c : ZMod q) :
    cfiBlock (CFIVertex.edge e c) = Sum.inr e := by rfl

private def edgeLE {V : Type w} [LinearOrder V] {G : SimpleGraph V}
    (e₁ e₂ : CFIEdge G) : Prop :=
  e₁.1.1 < e₂.1.1 ∨ (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≤ e₂.1.2)

private def blockLE {V : Type w} [LinearOrder V] {G : SimpleGraph V} :
    V ⊕ CFIEdge G → V ⊕ CFIEdge G → Prop
  | Sum.inl v₁, Sum.inl v₂ => v₁ ≤ v₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr e₁, Sum.inr e₂ => edgeLE e₁ e₂

private theorem blockLE_refl {V : Type w} [LinearOrder V] {G : SimpleGraph V}
    (b : V ⊕ CFIEdge G) : blockLE b b := by
  cases b with
  | inl v => exact le_refl v
  | inr e => exact Or.inr ⟨rfl, le_refl e.1.2⟩

private theorem blockLE_trans {V : Type w} [LinearOrder V] {G : SimpleGraph V}
    {b₁ b₂ b₃ : V ⊕ CFIEdge G} (h₁ : blockLE b₁ b₂) (h₂ : blockLE b₂ b₃) :
    blockLE b₁ b₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [blockLE, edgeLE] at h₁ h₂ ⊢
  · exact le_trans h₁ h₂
  · rcases h₁ with h1 | ⟨he1, h1⟩ <;> rcases h₂ with h2 | ⟨he2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans h1 h2⟩

private theorem blockLE_antisymm {V : Type w} [LinearOrder V] {G : SimpleGraph V}
    {b₁ b₂ : V ⊕ CFIEdge G} (h₁ : blockLE b₁ b₂) (h₂ : blockLE b₂ b₁) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [blockLE, edgeLE] at h₁ h₂
  · exact congrArg Sum.inl (le_antisymm h₁ h₂)
  · rcases h₁ with h1 | ⟨he1, h1⟩
    · rcases h₂ with h2 | ⟨he2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (lt_irrefl _ (he2 ▸ h1)).elim
    · rcases h₂ with h2 | ⟨_, h2⟩
      · exact (lt_irrefl _ (he1 ▸ h2)).elim
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext he1 (le_antisymm h1 h2)))

private theorem blockLE_total {V : Type w} [LinearOrder V] {G : SimpleGraph V}
    (b₁ b₂ : V ⊕ CFIEdge G) : blockLE b₁ b₂ ∨ blockLE b₂ b₁ := by
  cases b₁ with
  | inl v₁ =>
    cases b₂ with
    | inl v₂ => exact le_total v₁ v₂
    | inr _ => exact Or.inl trivial
  | inr e₁ =>
    cases b₂ with
    | inl _ => exact Or.inr trivial
    | inr e₂ =>
      rcases lt_trichotomy e₁.1.1 e₂.1.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases le_total e₁.1.2 e₂.1.2 with hle | hge
        · exact Or.inl (Or.inr ⟨heq, hle⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
      · exact Or.inr (Or.inl hgt)

/-- The `preord` binary relation on `CFIVertex G q`. -/
def cfiPreord {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (x y : CFIVertex G q) : Prop :=
  blockLE (cfiBlock x) (cfiBlock y)

theorem cfiPreord_iff {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (x y : CFIVertex G q) :
    cfiPreord x y ↔
      match x, y with
      | .vertex v₁ _ _, .vertex v₂ _ _ => v₁ ≤ v₂
      | .vertex _ _ _, .edge _ _ => True
      | .edge _ _, .vertex _ _ _ => False
      | .edge e₁ _, .edge e₂ _ =>
          e₁.1.1 < e₂.1.1 ∨ (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≤ e₂.1.2) := by
  cases x <;> cases y <;> rfl

/-- The `cyc` binary relation on `CFIVertex G q`: cyclic successor `(e, c) ↦ (e, c + 1)`. -/
def cfiCyc {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (x y : CFIVertex G q) : Prop :=
  ∃ (e : CFIEdge G) (c : ZMod q), x = .edge e c ∧ y = .edge e (c + 1)

theorem cfiCyc_iff {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (x y : CFIVertex G q) :
    cfiCyc x y ↔ ∃ (e : CFIEdge G) (c : ZMod q), x = .edge e c ∧ y = .edge e (c + 1) := by rfl

/-- The `inc` binary relation on `CFIVertex G q` for edge twist labeling `g : CFIEdge G → ZMod q`:
* at the lower endpoint `e.1.1` of `e`, `(v, a)` is incident to `(e, c)` iff `a(e) + g(e) = c`;
* at the upper endpoint `e.1.2` of `e`, `(v, a)` is incident to `(e, c)` iff `a(e) + c = 0`. -/
def cfiInc {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (g : CFIEdge G → ZMod q) (x y : CFIVertex G q) : Prop :=
  ∃ (v : V) (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
    (ha : ∑ e, a e = 0) (e : CFIEdge G) (c : ZMod q),
    x = .vertex v a ha ∧ y = .edge e c ∧
      ((∃ hlo : e.1.1 = v, a ⟨e, hlo ▸ mem_incidentEdges_lo e⟩ + g e = c) ∨
        (∃ hhi : e.1.2 = v, a ⟨e, hhi ▸ mem_incidentEdges_hi e⟩ + c = 0))

theorem cfiInc_iff {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (g : CFIEdge G → ZMod q) (x y : CFIVertex G q) :
    cfiInc g x y ↔
      ∃ (v : V) (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
        (ha : ∑ e, a e = 0) (e : CFIEdge G) (c : ZMod q),
        x = .vertex v a ha ∧ y = .edge e c ∧
          ((∃ hlo : e.1.1 = v, a ⟨e, hlo ▸ mem_incidentEdges_lo e⟩ + g e = c) ∨
            (∃ hhi : e.1.2 = v, a ⟨e, hhi ▸ mem_incidentEdges_hi e⟩ + c = 0)) := by rfl

/-- The carrier type of the `ℤ_q`-CFI structure `CFI_q(G, g)` tagged with its edge labeling `g`,
providing a canonical non-shadowing `cfiLanguage.Structure` instance. -/
@[ext]
structure CFIStruct {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (g : CFIEdge G → ZMod q) : Type w where
  /-- Underlying CFI vertex-gadget or edge-gadget element. -/
  val : CFIVertex G q

noncomputable instance {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} [NeZero q] (g : CFIEdge G → ZMod q) :
    Fintype (CFIStruct G g) :=
  Fintype.ofEquiv (CFIVertex G q)
    { toFun := CFIStruct.mk
      invFun := CFIStruct.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical `cfiLanguage`-structure on `CFIStruct G g`. -/
instance cfiLanguageStructure {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (g : CFIEdge G → ZMod q) :
    cfiLanguage.Structure (CFIStruct G g) where
  funMap fn _ := PEmpty.elim fn
  RelMap {n} R x :=
    match n, R with
    | 2, .preord => cfiPreord (x 0).val (x 1).val
    | 2, .cyc => cfiCyc (x 0).val (x 1).val
    | 2, .inc => cfiInc g (x 0).val (x 1).val
    | 0, R | 1, R | _ + 3, R => PEmpty.elim R

theorem cfiStruct_relMap_preord {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {g : CFIEdge G → ZMod q} (x : Fin 2 → CFIStruct G g) :
    Structure.RelMap (L := cfiLanguage) (n := 2) CFIRel.preord x ↔
      cfiPreord (x 0).val (x 1).val := by rfl

theorem cfiStruct_relMap_cyc {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {g : CFIEdge G → ZMod q} (x : Fin 2 → CFIStruct G g) :
    Structure.RelMap (L := cfiLanguage) (n := 2) CFIRel.cyc x ↔
      cfiCyc (x 0).val (x 1).val := by rfl

theorem cfiStruct_relMap_inc {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {g : CFIEdge G → ZMod q} (x : Fin 2 → CFIStruct G g) :
    Structure.RelMap (L := cfiLanguage) (n := 2) CFIRel.inc x ↔
      cfiInc g (x 0).val (x 1).val := by rfl

/-- The CFI property for `g : CFIEdge G → ZMod q`: the sum of edge labels vanishes (`∑ e, g e = 0`)
(Section 5.2). -/
def HasCFIProperty {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (g : CFIEdge G → ZMod q) : Prop :=
  ∑ e : CFIEdge G, g e = 0

theorem hasCFIProperty_iff {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {g : CFIEdge G → ZMod q} :
    HasCFIProperty g ↔ ∑ e : CFIEdge G, g e = 0 := by rfl

/-! ### Block preservation, shift isomorphisms, and double counting -/

section CFIMachinery

variable {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ}

private theorem cfiInc_lo_iff (g : CFIEdge G → ZMod q) (e : CFIEdge G)
    (a : { e' : CFIEdge G // e' ∈ incidentEdges G e.1.1 } → ZMod q) (ha : ∑ e', a e' = 0)
    (c : ZMod q) :
    cfiInc g (.vertex e.1.1 a ha) (.edge e c) ↔ a ⟨e, mem_incidentEdges_lo e⟩ + g e = c := by
  constructor
  · rintro ⟨v, a', ha', e', c', hv, he, hcase⟩
    cases hv
    cases he
    rcases hcase with ⟨_, hlo⟩ | ⟨hhi, _⟩
    · exact hlo
    · exact (ne_of_lt e.2.1 hhi.symm).elim
  · intro hlo
    exact ⟨e.1.1, a, ha, e, c, rfl, rfl, Or.inl ⟨rfl, hlo⟩⟩

private theorem cfiInc_hi_iff (g : CFIEdge G → ZMod q) (e : CFIEdge G)
    (a : { e' : CFIEdge G // e' ∈ incidentEdges G e.1.2 } → ZMod q) (ha : ∑ e', a e' = 0)
    (c : ZMod q) :
    cfiInc g (.vertex e.1.2 a ha) (.edge e c) ↔ a ⟨e, mem_incidentEdges_hi e⟩ + c = 0 := by
  constructor
  · rintro ⟨v, a', ha', e', c', hv, he, hcase⟩
    cases hv
    cases he
    rcases hcase with ⟨hlo, _⟩ | ⟨_, hhi⟩
    · exact (ne_of_lt e.2.1 hlo).elim
    · exact hhi
  · intro hhi
    exact ⟨e.1.2, a, ha, e, c, rfl, rfl, Or.inr ⟨rfl, hhi⟩⟩

/-- Every block `b : V ⊕ CFIEdge G` is inhabited in `CFIVertex G q`. -/
private def blockRep (b : V ⊕ CFIEdge G) : CFIVertex G q :=
  match b with
  | Sum.inl v => zeroVertex G q v
  | Sum.inr e => .edge e 0

private theorem cfiBlock_blockRep (b : V ⊕ CFIEdge G) :
    cfiBlock (G := G) (q := q) (blockRep b) = b := by
  cases b <;> rfl

/-- Number of elements strictly below `x` in the block preorder `cfiPreord`. -/
private noncomputable def strictLowerCount [NeZero q] (x : CFIVertex G q) : ℕ := by
  classical
  exact (Finset.univ.filter fun y : CFIVertex G q ↦ cfiPreord y x ∧ ¬ cfiPreord x y).card

private theorem strictLowerCount_lt_of_blockLT [NeZero q] {x₁ x₂ : CFIVertex G q}
    (h12 : blockLE (cfiBlock x₁) (cfiBlock x₂)) (h21 : ¬ blockLE (cfiBlock x₂) (cfiBlock x₁)) :
    strictLowerCount x₁ < strictLowerCount x₂ := by
  classical
  unfold strictLowerCount
  refine Finset.card_lt_card ?_
  have hsub :
      (Finset.univ.filter fun y : CFIVertex G q ↦ cfiPreord y x₁ ∧ ¬ cfiPreord x₁ y) ⊆
        (Finset.univ.filter fun y : CFIVertex G q ↦ cfiPreord y x₂ ∧ ¬ cfiPreord x₂ y) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ y, blockLE_trans hy.2.1 h12, fun hle ↦ hy.2.2 (blockLE_trans h12 hle)⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨blockRep (cfiBlock x₁), ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp only [cfiPreord, cfiBlock_blockRep]; exact ⟨h12, h21⟩⟩
  · rw [Finset.mem_filter]
    rintro ⟨_, _, hnot⟩
    exact hnot (by simp only [cfiPreord, cfiBlock_blockRep]; exact blockLE_refl _)

private theorem cfiBlock_eq_of_strictLowerCount_eq [NeZero q] {x₁ x₂ : CFIVertex G q}
    (h : strictLowerCount x₁ = strictLowerCount x₂) :
    cfiBlock x₁ = cfiBlock x₂ := by
  rcases blockLE_total (cfiBlock x₁) (cfiBlock x₂) with h12 | h21
  · by_cases h21 : blockLE (cfiBlock x₂) (cfiBlock x₁)
    · exact blockLE_antisymm h12 h21
    · exact (ne_of_lt (strictLowerCount_lt_of_blockLT h12 h21) h).elim
  · by_cases h12 : blockLE (cfiBlock x₁) (cfiBlock x₂)
    · exact blockLE_antisymm h12 h21
    · exact (ne_of_gt (strictLowerCount_lt_of_blockLT h21 h12) h).elim

private theorem cfiBlock_eq_of_bij_preord [NeZero q] {x y : CFIVertex G q}
    (b : CFIVertex G q ≃ CFIVertex G q)
    (hb : ∀ z : CFIVertex G q,
      (cfiPreord z x ∧ ¬ cfiPreord x z) ↔ (cfiPreord (b z) y ∧ ¬ cfiPreord y (b z))) :
    cfiBlock y = cfiBlock x := by
  classical
  apply cfiBlock_eq_of_strictLowerCount_eq
  unfold strictLowerCount
  symm
  refine Finset.card_bij (fun z _ ↦ b z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact (hb z).1 hz
  · intro z₁ _ z₂ _ heq
    exact b.injective heq
  · intro w hw
    refine ⟨b.symm w, ?_, b.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (hb (b.symm w)).2 (by simpa only [Equiv.apply_symm_apply] using hw)

/-- Construct an explicit `cfiLanguage`-isomorphism `CFIStruct G g ≃[cfiLanguage] CFIStruct G h`
from zero-sum vertex shifts `bShift` and edge shifts `dShift` satisfying the lower and upper
endpoint compatibility equations. -/
def cfiShiftIso {g h : CFIEdge G → ZMod q}
    (bShift : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
    (hb : ∀ v : V, ∑ e, bShift v e = 0)
    (dShift : CFIEdge G → ZMod q)
    (hLo : ∀ e : CFIEdge G, bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e = g e + dShift e)
    (hHi : ∀ e : CFIEdge G, bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e = 0) :
    CFIStruct G g ≃[cfiLanguage] CFIStruct G h :=
  let fwd : CFIVertex G q → CFIVertex G q := fun
    | .vertex v a ha =>
        .vertex v (fun e ↦ a e + bShift v e) (by rw [Finset.sum_add_distrib, ha, hb v, add_zero])
    | .edge e c => .edge e (c + dShift e)
  let bwd : CFIVertex G q → CFIVertex G q := fun
    | .vertex v a ha =>
        .vertex v (fun e ↦ a e - bShift v e)
          (by rw [Finset.sum_sub_distrib, ha, hb v, sub_zero])
    | .edge e c => .edge e (c - dShift e)
  { toFun := fun x ↦ ⟨fwd x.val⟩
    invFun := fun x ↦ ⟨bwd x.val⟩
    left_inv := fun ⟨x⟩ ↦ by
      apply CFIStruct.ext
      cases x with
      | vertex v a ha =>
        simp only [fwd, bwd]
        congr 1
        funext e
        exact add_sub_cancel_right (a e) (bShift v e)
      | edge e c =>
        simp only [fwd, bwd]
        exact congrArg (CFIVertex.edge e) (add_sub_cancel_right c (dShift e))
    right_inv := fun ⟨x⟩ ↦ by
      apply CFIStruct.ext
      cases x with
      | vertex v a ha =>
        simp only [fwd, bwd]
        congr 1
        funext e
        exact sub_add_cancel (a e) (bShift v e)
      | edge e c =>
        simp only [fwd, bwd]
        exact congrArg (CFIVertex.edge e) (sub_add_cancel c (dShift e))
    map_fun' := fun {n} fn _ ↦ PEmpty.elim fn
    map_rel' := fun {n} R x ↦ by
      match n, R with
      | 0, R | 1, R | _ + 3, R => exact PEmpty.elim R
      | 2, .preord =>
        rw [cfiStruct_relMap_preord, cfiStruct_relMap_preord]
        have hblk : ∀ z : CFIVertex G q, cfiBlock (fwd z) = cfiBlock z := fun z ↦ by
          cases z <;> rfl
        simp only [Function.comp_apply, cfiPreord, hblk]
      | 2, .cyc =>
        rw [cfiStruct_relMap_cyc, cfiStruct_relMap_cyc]
        simp only [Function.comp_apply, cfiCyc]
        rcases x 0 with ⟨x0⟩
        rcases x 1 with ⟨x1⟩
        cases x0 <;> cases x1 <;> simp only [fwd]
        · constructor <;> rintro ⟨_, _, h1, _⟩ <;> cases h1
        · constructor <;> rintro ⟨_, _, h1, _⟩ <;> cases h1
        · constructor <;> rintro ⟨_, _, _, h2⟩ <;> cases h2
        · rename_i e₁ c₁ e₂ c₂
          constructor
          · rintro ⟨e, c, h1, h2⟩
            injection h1 with he1 hc1
            injection h2 with he2 hc2
            subst e
            subst e₂
            subst c
            refine ⟨e₁, c₁, rfl, ?_⟩
            have hc : c₁ + 1 + dShift e₁ = c₂ + dShift e₁ := by
              calc
                c₁ + 1 + dShift e₁ = c₁ + dShift e₁ + 1 := add_right_comm c₁ 1 (dShift e₁)
                _ = c₂ + dShift e₁ := hc2.symm
            have hc' : c₁ + 1 = c₂ := add_right_cancel hc
            rw [hc']
          · rintro ⟨e, c, h1, h2⟩
            cases h1
            cases h2
            refine ⟨e₁, c₁ + dShift e₁, rfl, ?_⟩
            congr 1
            rw [add_right_comm]
      | 2, .inc =>
        rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc]
        simp only [Function.comp_apply]
        rcases x 0 with ⟨x0⟩
        rcases x 1 with ⟨x1⟩
        cases x0 <;> cases x1 <;> simp only [fwd]
        · constructor <;> rintro ⟨_, _, _, _, _, _, h2, _⟩ <;> cases h2
        · rename_i v a ha e c
          by_cases hlo : e.1.1 = v
          · subst hlo
            rw [cfiInc_lo_iff h e _ _ (c + dShift e), cfiInc_lo_iff g e a ha c]
            have hL := hLo e
            constructor
            · intro H
              have H1 : a ⟨e, mem_incidentEdges_lo e⟩ + g e + dShift e = c + dShift e := by
                calc
                  a ⟨e, mem_incidentEdges_lo e⟩ + g e + dShift e
                    = a ⟨e, mem_incidentEdges_lo e⟩ + (g e + dShift e) := add_assoc _ _ _
                  _ = a ⟨e, mem_incidentEdges_lo e⟩ +
                        (bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e) := by rw [hL]
                  _ = a ⟨e, mem_incidentEdges_lo e⟩ +
                        bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e := (add_assoc _ _ _).symm
                  _ = c + dShift e := H
              exact add_right_cancel H1
            · intro H
              calc
                a ⟨e, mem_incidentEdges_lo e⟩ + bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e
                  = a ⟨e, mem_incidentEdges_lo e⟩ +
                      (bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e) := add_assoc _ _ _
                _ = a ⟨e, mem_incidentEdges_lo e⟩ + (g e + dShift e) := by rw [hL]
                _ = (a ⟨e, mem_incidentEdges_lo e⟩ + g e) + dShift e := (add_assoc _ _ _).symm
                _ = c + dShift e := by rw [H]
          · by_cases hhi : e.1.2 = v
            · subst hhi
              rw [cfiInc_hi_iff h e _ _ (c + dShift e), cfiInc_hi_iff g e a ha c]
              have hH := hHi e
              constructor
              · intro H
                calc
                  a ⟨e, mem_incidentEdges_hi e⟩ + c
                    = a ⟨e, mem_incidentEdges_hi e⟩ + c + 0 := (add_zero _).symm
                  _ = a ⟨e, mem_incidentEdges_hi e⟩ + c +
                        (bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e) := by rw [hH]
                  _ = (a ⟨e, mem_incidentEdges_hi e⟩ +
                        bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩) + (c + dShift e) := by
                        rw [add_add_add_comm]
                  _ = 0 := H
              · intro H
                calc
                  (a ⟨e, mem_incidentEdges_hi e⟩ + bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩) +
                      (c + dShift e)
                    = (a ⟨e, mem_incidentEdges_hi e⟩ + c) +
                        (bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e) :=
                        add_add_add_comm _ _ _ _
                  _ = 0 + 0 := by rw [H, hH]
                  _ = 0 := add_zero 0
            · constructor
              · rintro ⟨_, _, _, _, _, hv, he, hcase⟩
                cases hv; cases he
                rcases hcase with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact (hlo h1).elim
                · exact (hhi h2).elim
              · rintro ⟨_, _, _, _, _, hv, he, hcase⟩
                cases hv; cases he
                rcases hcase with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact (hlo h1).elim
                · exact (hhi h2).elim
        · constructor <;> rintro ⟨_, _, _, _, _, h1, _, _⟩ <;> cases h1
        · constructor <;> rintro ⟨_, _, _, _, _, h1, _, _⟩ <;> cases h1 }

theorem cfiShiftIso_vertex {g h : CFIEdge G → ZMod q}
    (bShift : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
    (hb : ∀ v : V, ∑ e, bShift v e = 0) (dShift : CFIEdge G → ZMod q)
    (hLo : ∀ e : CFIEdge G, bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e = g e + dShift e)
    (hHi : ∀ e : CFIEdge G, bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e = 0)
    (v : V) (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q) (ha : ∑ e, a e = 0) :
    (cfiShiftIso bShift hb dShift hLo hHi ⟨.vertex v a ha⟩).val =
      .vertex v (fun e ↦ a e + bShift v e)
        (by rw [Finset.sum_add_distrib, ha, hb v, add_zero]) := by rfl

theorem cfiShiftIso_edge {g h : CFIEdge G → ZMod q}
    (bShift : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q)
    (hb : ∀ v : V, ∑ e, bShift v e = 0) (dShift : CFIEdge G → ZMod q)
    (hLo : ∀ e : CFIEdge G, bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e = g e + dShift e)
    (hHi : ∀ e : CFIEdge G, bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e = 0)
    (e : CFIEdge G) (c : ZMod q) :
    (cfiShiftIso bShift hb dShift hLo hHi ⟨.edge e c⟩).val = .edge e (c + dShift e) := by rfl

/-- Double-counting identity over vertex-edge flags of `(G, <)`. -/
private theorem sum_flags_eq_sum_edges
    (F : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q) :
    (∑ v : V, ∑ e : { e : CFIEdge G // e ∈ incidentEdges G v }, F v e) =
      ∑ e : CFIEdge G,
        (F e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + F e.1.2 ⟨e, mem_incidentEdges_hi e⟩) := by
  classical
  let F' : V → CFIEdge G → ZMod q := fun v e ↦
    if h : e ∈ incidentEdges G v then F v ⟨e, h⟩ else 0
  have hleft : ∀ v : V,
      (∑ e : { e : CFIEdge G // e ∈ incidentEdges G v }, F v e) = ∑ e : CFIEdge G, F' v e := by
    intro v
    rw [Finset.univ_eq_attach]
    have h1 : (∑ e ∈ (incidentEdges G v).attach, F v e) =
        ∑ e ∈ incidentEdges G v, F' v e := by
      rw [← Finset.sum_attach (incidentEdges G v) (F' v)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [F', e.2]
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
    simp [F', hnot]
  have h1 : (∑ v : V, ∑ e : { e : CFIEdge G // e ∈ incidentEdges G v }, F v e) =
      ∑ e : CFIEdge G, ∑ v : V, F' v e := by
    simp_rw [hleft]
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsub : {e.1.1, e.1.2} ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (ne_of_lt e.2.1)]
    simp [F', mem_incidentEdges_lo e, mem_incidentEdges_hi e]
  · intro v _ hv
    have hnot : e ∉ incidentEdges G v := by
      rw [mem_incidentEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rintro (h1 | h2)
      · exact hv.1 h1.symm
      · exact hv.2 h2.symm
    simp [F', hnot]

/-- Single-step vertex-edge shift along an edge `u ~ v`: assigns `+δ` at `(u, e)` and `-δ` at
`(v, e)`, with edge sum `0` everywhere and vertex sum `+δ` at `u`, `-δ` at `v`. -/
def stepShift (u v : V) (hadj : G.Adj u v) (δ : ZMod q)
    (x : V) (e : { e : CFIEdge G // e ∈ incidentEdges G x }) : ZMod q :=
  if e.1 = mkCFIEdge u v hadj then
    (if x = u then δ else 0) - (if x = v then δ else 0)
  else 0

theorem stepShift_eq_zero_of_ne_edge (u v : V) (hadj : G.Adj u v) (δ : ZMod q) (x : V)
    (e : { e : CFIEdge G // e ∈ incidentEdges G x }) (h : e.1 ≠ mkCFIEdge u v hadj) :
    stepShift u v hadj δ x e = 0 := by
  simp [stepShift, h]

theorem stepShift_eq_zero_of_ne_endpoints (u v : V) (hadj : G.Adj u v) (δ : ZMod q) (x : V)
    (e : { e : CFIEdge G // e ∈ incidentEdges G x }) (hu : x ≠ u) (hv : x ≠ v) :
    stepShift u v hadj δ x e = 0 := by
  simp [stepShift, hu, hv]

theorem sum_stepShift_vertex (u v : V) (hadj : G.Adj u v) (δ : ZMod q) (x : V) :
    (∑ e : { e : CFIEdge G // e ∈ incidentEdges G x }, stepShift u v hadj δ x e) =
      (if x = u then δ else 0) - (if x = v then δ else 0) := by
  classical
  by_cases hxu : x = u
  · subst hxu
    have hmem : mkCFIEdge x v hadj ∈ incidentEdges G x := by
      unfold mkCFIEdge
      rw [mem_incidentEdges_iff]
      split_ifs <;> simp
    have hne : x ≠ v := G.ne_of_adj hadj
    rw [Finset.sum_eq_single ⟨mkCFIEdge x v hadj, hmem⟩]
    · simp [stepShift, hne]
    · intro e _ hne_e
      have hne1 : e.1 ≠ mkCFIEdge x v hadj := fun h ↦ hne_e (Subtype.ext h)
      simp [stepShift, hne1]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · by_cases hxv : x = v
    · subst hxv
      have hmem : mkCFIEdge u x hadj ∈ incidentEdges G x := by
        unfold mkCFIEdge
        rw [mem_incidentEdges_iff]
        split_ifs <;> simp
      rw [Finset.sum_eq_single ⟨mkCFIEdge u x hadj, hmem⟩]
      · simp [stepShift, hxu]
      · intro e _ hne_e
        have hne1 : e.1 ≠ mkCFIEdge u x hadj := fun h ↦ hne_e (Subtype.ext h)
        simp [stepShift, hne1]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · have hzero : ∀ e : { e : CFIEdge G // e ∈ incidentEdges G x },
          stepShift u v hadj δ x e = 0 := fun e ↦ by
        simp [stepShift, hxu, hxv]
      simp [hzero, hxu, hxv]

theorem edge_sum_stepShift (u v : V) (hadj : G.Adj u v) (δ : ZMod q) (e : CFIEdge G) :
    stepShift u v hadj δ e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
      stepShift u v hadj δ e.1.2 ⟨e, mem_incidentEdges_hi e⟩ = 0 := by
  by_cases he : e = mkCFIEdge u v hadj
  · subst he
    have hne : u ≠ v := G.ne_of_adj hadj
    unfold stepShift mkCFIEdge
    by_cases hlt : u < v
    · simp [hlt, hne, hne.symm]
    · simp [hlt, hne, hne.symm]
  · simp [stepShift, he]

/-- Sum of `stepShift` along a graph walk `p : G.Walk u w`: vertex sum is `+δ` at `u` and `-δ` at
`w`, while every edge sum is `0`. -/
private def walkShift {u w : V} (p : G.Walk u w) (δ : ZMod q) :
    ∀ x : V, { e : CFIEdge G // e ∈ incidentEdges G x } → ZMod q :=
  match p with
  | .nil => fun _ _ ↦ 0
  | .cons hadj p' => fun x e ↦ stepShift _ _ hadj δ x e + walkShift p' δ x e

private theorem sum_walkShift_vertex {u w : V} (p : G.Walk u w) (δ : ZMod q) (x : V) :
    (∑ e : { e : CFIEdge G // e ∈ incidentEdges G x }, walkShift p δ x e) =
      (if x = u then δ else 0) - (if x = w then δ else 0) := by
  induction p with
  | nil => simp [walkShift]
  | @cons a b c hadj p' ih =>
    simp only [walkShift, Finset.sum_add_distrib, sum_stepShift_vertex a b hadj δ x, ih]
    exact sub_add_sub_cancel _ _ _

private theorem edge_sum_walkShift {u w : V} (p : G.Walk u w) (δ : ZMod q) (e : CFIEdge G) :
    walkShift p δ e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
      walkShift p δ e.1.2 ⟨e, mem_incidentEdges_hi e⟩ = 0 := by
  induction p with
  | nil => simp [walkShift]
  | @cons a b c hadj p' ih =>
    simp only [walkShift]
    rw [add_add_add_comm, edge_sum_stepShift a b hadj δ e, ih, add_zero]

/-- Elementary shift putting `+δ` on the lower endpoint of a single edge `e₀` and `0` elsewhere. -/
def singleLoShift (e₀ : CFIEdge G) (δ : ZMod q)
    (x : V) (e : { e : CFIEdge G // e ∈ incidentEdges G x }) : ZMod q :=
  if x = e₀.1.1 ∧ e.1 = e₀ then δ else 0

theorem singleLoShift_eq_zero_of_ne_lo (e₀ : CFIEdge G) (δ : ZMod q) (x : V)
    (e : { e : CFIEdge G // e ∈ incidentEdges G x }) (h : x ≠ e₀.1.1) :
    singleLoShift e₀ δ x e = 0 := by
  simp [singleLoShift, h]

theorem sum_singleLoShift_vertex (e₀ : CFIEdge G) (δ : ZMod q) (x : V) :
    (∑ e : { e : CFIEdge G // e ∈ incidentEdges G x }, singleLoShift e₀ δ x e) =
      if x = e₀.1.1 then δ else 0 := by
  classical
  by_cases hx : x = e₀.1.1
  · subst hx
    rw [Finset.sum_eq_single ⟨e₀, mem_incidentEdges_lo e₀⟩]
    · simp [singleLoShift]
    · intro e _ hne
      have hne1 : e.1 ≠ e₀ := fun h ↦ hne (Subtype.ext h)
      simp [singleLoShift, hne1]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · simp [singleLoShift, hx]

theorem edge_sum_singleLoShift (e₀ : CFIEdge G) (δ : ZMod q) (e : CFIEdge G) :
    singleLoShift e₀ δ e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
      singleLoShift e₀ δ e.1.2 ⟨e, mem_incidentEdges_hi e⟩ =
      if e = e₀ then δ else 0 := by
  by_cases he : e = e₀
  · subst he
    simp [singleLoShift, ne_of_gt e.2.1]
  · simp [singleLoShift, he]

/-- Extract the coordinate of an edge element (returning `0` on vertex elements). -/
private def edgeCoord (x : CFIVertex G q) : ZMod q :=
  match x with
  | .edge _ c => c
  | .vertex _ _ _ => 0

/-- Extract the `e`-th coordinate of a vertex element at vertex `v` (returning `0` otherwise). -/
private def vertexCoord (v : V) (e : { e : CFIEdge G // e ∈ incidentEdges G v })
    (x : CFIVertex G q) : ZMod q :=
  match x with
  | .vertex v' a _ => if h : v' = v then a ⟨e.1, h ▸ e.2⟩ else 0
  | .edge _ _ => 0

private theorem sum_vertexCoord_eq_zero (v : V) (x : CFIVertex G q) :
    (∑ e : { e : CFIEdge G // e ∈ incidentEdges G v }, vertexCoord v e x) = 0 := by
  cases x with
  | edge _ _ => simp [vertexCoord]
  | vertex v' a ha =>
    by_cases h : v' = v
    · subst h
      simpa only [vertexCoord, ↓reduceDIte] using ha
    · simp [vertexCoord, h]

private theorem zsmul_finset_sum_zmod {ι : Type*} (t : Finset ι) (α : ℤ) (g : ι → ZMod q) :
    α • (∑ i ∈ t, g i) = ∑ i ∈ t, α • g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

private theorem finset_sum_zsmul_zmod {ι : Type*} (t : Finset ι) (c : ι → ℤ) (b : ZMod q) :
    (∑ i ∈ t, c i • b) = (∑ i ∈ t, c i) • b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_zsmul]

end CFIMachinery

/-! ### Fact 9: Isomorphism characterization of `ℤ_q`-CFI structures (Section 5.2) -/

/-- Forward direction of Fact 9 (holds for any ordered graph `G`, even disconnected): if
`CFI_q(G, g) ≅ CFI_q(G, h)`, then `∑ e, g e = ∑ e, h e`. -/
theorem sum_eq_of_equiv_cfiStruct {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} [NeZero q] {g h : CFIEdge G → ZMod q}
    (φ : CFIStruct G g ≃[cfiLanguage] CFIStruct G h) :
    ∑ e : CFIEdge G, g e = ∑ e : CFIEdge G, h e := by
  have hblk : ∀ x : CFIVertex G q, cfiBlock (φ ⟨x⟩).val = cfiBlock x := fun x ↦ by
    refine cfiBlock_eq_of_bij_preord
      { toFun := fun z ↦ (φ ⟨z⟩).val
        invFun := fun z ↦ (φ.symm ⟨z⟩).val
        left_inv := fun z ↦ congrArg CFIStruct.val (φ.symm_apply_apply ⟨z⟩)
        right_inv := fun z ↦ congrArg CFIStruct.val (φ.apply_symm_apply ⟨z⟩) }
      fun z ↦ ?_
    have h1 := φ.map_rel (n := 2) CFIRel.preord ![⟨z⟩, ⟨x⟩]
    have h2 := φ.map_rel (n := 2) CFIRel.preord ![⟨x⟩, ⟨z⟩]
    rw [cfiStruct_relMap_preord, cfiStruct_relMap_preord] at h1 h2
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    exact ⟨fun ⟨hzx, hxz⟩ ↦ ⟨h1.2 hzx, fun h' ↦ hxz (h2.1 h')⟩,
      fun ⟨hzx, hxz⟩ ↦ ⟨h1.1 hzx, fun h' ↦ hxz (h2.2 h')⟩⟩
  have hedge_val : ∀ (e : CFIEdge G) (c : ZMod q),
      (φ ⟨.edge e c⟩).val = .edge e (edgeCoord (φ ⟨.edge e c⟩).val) := by
    intro e c
    have hb := hblk (.edge e c)
    cases hval : (φ ⟨.edge e c⟩).val with
    | vertex v a ha =>
      rw [hval] at hb
      simp [cfiBlock] at hb
    | edge e' c' =>
      rw [hval] at hb
      simp only [cfiBlock, Sum.inr.injEq] at hb
      subst hb
      rfl
  let d : CFIEdge G → ZMod q := fun e ↦ edgeCoord (φ ⟨.edge e 0⟩).val
  have hedge_shift : ∀ (e : CFIEdge G) (c : ZMod q),
      edgeCoord (φ ⟨.edge e c⟩).val = c + d e := by
    intro e c
    have hstep : ∀ a : ZMod q,
        edgeCoord (φ ⟨.edge e (a + 1)⟩).val = edgeCoord (φ ⟨.edge e a⟩).val + 1 := by
      intro a
      have hcyc := (φ.map_rel (n := 2) CFIRel.cyc ![⟨.edge e a⟩, ⟨.edge e (a + 1)⟩]).2
      rw [cfiStruct_relMap_cyc, cfiStruct_relMap_cyc] at hcyc
      have hsrc : cfiCyc (.edge e a) (.edge e (a + 1)) := ⟨e, a, rfl, rfl⟩
      have htgt := hcyc (by simpa using hsrc)
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at htgt
      rw [hedge_val e a, hedge_val e (a + 1)] at htgt
      rcases htgt with ⟨e', c', h1, h2⟩
      injection h1 with _ hc1
      injection h2 with _ hc2
      exact hc2.trans (congrArg (· + 1) hc1.symm)
    have hnat : ∀ n : ℕ, edgeCoord (φ ⟨.edge e (n : ZMod q)⟩).val = (n : ZMod q) + d e := by
      intro n
      induction n with
      | zero => simp [d]
      | succ n ih =>
        rw [Nat.cast_succ, hstep (n : ZMod q), ih, add_right_comm]
    have hc := hnat c.val
    rwa [ZMod.natCast_zmod_val] at hc
  let b : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q :=
    fun v e ↦ vertexCoord v e (φ ⟨zeroVertex G q v⟩).val
  have hb_sum : ∀ v : V, ∑ e, b v e = 0 := fun v ↦ sum_vertexCoord_eq_zero v _
  have hvertex_eq : ∀ v : V,
      (φ ⟨zeroVertex G q v⟩).val = .vertex v (b v) (hb_sum v) := by
    intro v
    have hb := hblk (zeroVertex G q v)
    cases hval : (φ ⟨zeroVertex G q v⟩).val with
    | edge e c =>
      rw [hval] at hb
      simp [cfiBlock, zeroVertex] at hb
    | vertex v' a ha =>
      rw [hval] at hb
      simp only [cfiBlock, zeroVertex, Sum.inl.injEq] at hb
      subst v'
      have hfun : b v = a := by
        funext e
        simp [b, hval, vertexCoord]
      congr 1
      exact hfun.symm
  have hedge_sum : ∀ e : CFIEdge G,
      b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + b e.1.2 ⟨e, mem_incidentEdges_hi e⟩ = g e - h e := by
    intro e
    have hlo_inc : cfiInc h (φ ⟨zeroVertex G q e.1.1⟩).val (φ ⟨.edge e (g e)⟩).val := by
      have h1 := (φ.map_rel (n := 2) CFIRel.inc ![⟨zeroVertex G q e.1.1⟩, ⟨.edge e (g e)⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at h1
      have hsrc : cfiInc g (zeroVertex G q e.1.1) (.edge e (g e)) :=
        (cfiInc_lo_iff g e _ _ (g e)).2 (zero_add (g e))
      simpa using h1 (by simpa using hsrc)
    rw [hvertex_eq e.1.1, hedge_val e (g e), hedge_shift e (g e),
      cfiInc_lo_iff h e (b e.1.1) (hb_sum e.1.1)] at hlo_inc
    have hhi_inc : cfiInc h (φ ⟨zeroVertex G q e.1.2⟩).val (φ ⟨.edge e 0⟩).val := by
      have h1 := (φ.map_rel (n := 2) CFIRel.inc ![⟨zeroVertex G q e.1.2⟩, ⟨.edge e 0⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at h1
      have hsrc : cfiInc g (zeroVertex G q e.1.2) (.edge e 0) :=
        (cfiInc_hi_iff g e _ _ 0).2 (add_zero 0)
      simpa using h1 (by simpa using hsrc)
    rw [hvertex_eq e.1.2, hedge_val e 0, hedge_shift e 0, zero_add,
      cfiInc_hi_iff h e (b e.1.2) (hb_sum e.1.2)] at hhi_inc
    have h1 : b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e +
        (b e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + d e) = g e + d e + 0 := by
      rw [hlo_inc, hhi_inc]
    have h2 : (b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + b e.1.2 ⟨e, mem_incidentEdges_hi e⟩) +
        h e + d e = g e + d e := by
      calc
        (b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + b e.1.2 ⟨e, mem_incidentEdges_hi e⟩) +
            h e + d e
          = (b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e) +
              (b e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + d e) := by
              rw [add_assoc, add_add_add_comm]
        _ = g e + d e + 0 := h1
        _ = g e + d e := add_zero _
    have h3 : b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + b e.1.2 ⟨e, mem_incidentEdges_hi e⟩ +
        h e = g e := add_right_cancel h2
    exact eq_sub_of_add_eq h3
  have hzero : (∑ e : CFIEdge G, (g e - h e)) = 0 := by
    calc
      ∑ e : CFIEdge G, (g e - h e)
        = ∑ e : CFIEdge G,
            (b e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + b e.1.2 ⟨e, mem_incidentEdges_hi e⟩) :=
          Finset.sum_congr rfl fun e _ ↦ (hedge_sum e).symm
      _ = ∑ v : V, ∑ e : { e : CFIEdge G // e ∈ incidentEdges G v }, b v e :=
          (sum_flags_eq_sum_edges b).symm
      _ = ∑ _ : V, (0 : ZMod q) := Finset.sum_congr rfl fun v _ ↦ hb_sum v
      _ = 0 := Finset.sum_const_zero
  rw [Finset.sum_sub_distrib] at hzero
  exact sub_eq_zero.1 hzero

/-- Fact 9 (Section 5.2): for any connected finite linearly ordered simple graph `G`, any `q ≥ 1`,
and any edge labelings `g, h : CFIEdge G → ZMod q`,
`CFI_q(G, g) ≅ CFI_q(G, h) ↔ ∑ e, g e = ∑ e, h e`. -/
theorem nonempty_equiv_cfiStruct_iff_sum_eq {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q] (hconn : G.Connected)
    (g h : CFIEdge G → ZMod q) :
    Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) ↔
      ∑ e : CFIEdge G, g e = ∑ e : CFIEdge G, h e := by
  constructor
  · rintro ⟨φ⟩
    exact sum_eq_of_equiv_cfiStruct φ
  · intro hsum
    rcases hconn.nonempty with ⟨v₀⟩
    have hwalk : ∀ v : V, Nonempty (G.Walk v v₀) := fun v ↦ hconn v v₀
    let p : ∀ e : CFIEdge G, G.Walk e.1.1 v₀ := fun e ↦ Classical.choice (hwalk e.1.1)
    let bShift : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q :=
      fun v e ↦ ∑ e₀ : CFIEdge G,
        (singleLoShift e₀ (g e₀ - h e₀) v e - walkShift (p e₀) (g e₀ - h e₀) v e)
    have hb_sum : ∀ v : V, ∑ e, bShift v e = 0 := by
      intro v
      dsimp only [bShift]
      rw [Finset.sum_comm]
      have hterm : ∀ e₀ : CFIEdge G,
          (∑ e : { e : CFIEdge G // e ∈ incidentEdges G v },
            (singleLoShift e₀ (g e₀ - h e₀) v e - walkShift (p e₀) (g e₀ - h e₀) v e)) =
            if v = v₀ then g e₀ - h e₀ else 0 := by
        intro e₀
        rw [Finset.sum_sub_distrib, sum_singleLoShift_vertex, sum_walkShift_vertex]
        exact sub_sub_cancel _ _
      simp_rw [hterm]
      by_cases hv : v = v₀
      · simp only [hv, ↓reduceIte, Finset.sum_sub_distrib, hsum, sub_self]
      · simp [hv]
    have hedge_sum : ∀ e : CFIEdge G,
        bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
          bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ = g e - h e := by
      intro e
      dsimp only [bShift]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ e₀ : CFIEdge G,
          (singleLoShift e₀ (g e₀ - h e₀) e.1.1 ⟨e, mem_incidentEdges_lo e⟩ -
              walkShift (p e₀) (g e₀ - h e₀) e.1.1 ⟨e, mem_incidentEdges_lo e⟩) +
            (singleLoShift e₀ (g e₀ - h e₀) e.1.2 ⟨e, mem_incidentEdges_hi e⟩ -
              walkShift (p e₀) (g e₀ - h e₀) e.1.2 ⟨e, mem_incidentEdges_hi e⟩) =
            if e = e₀ then g e₀ - h e₀ else 0 := by
        intro e₀
        have h1 : ∀ a b c d : ZMod q, (a - b) + (c - d) = (a + c) - (b + d) := fun a b c d ↦ by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
        rw [h1, edge_sum_singleLoShift, edge_sum_walkShift, sub_zero]
      simp_rw [hterm]
      simp
    let dShift : CFIEdge G → ZMod q := fun e ↦ -bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩
    refine ⟨cfiShiftIso bShift hb_sum dShift ?_ ?_⟩
    · intro e
      have he := hedge_sum e
      dsimp only [dShift]
      have h1 : bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e =
          g e - bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ := by
        have h2 : bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
            bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + h e = g e := by
          rw [he, sub_add_cancel]
        exact eq_sub_of_add_eq (by rwa [add_right_comm] at h2)
      rw [sub_eq_add_neg] at h1
      exact h1
    · intro e
      exact add_neg_cancel _

/-- Sharpness witness for Fact 9: connectedness of `G` is necessary for the `←` direction.
On the disconnected graph on `Fin 4` consisting of two disjoint edges `{0, 1}` and `{2, 3}`,
the labeling `g = 1` on both edges over `ZMod 2` satisfies `∑ g = 0 = ∑ 0`, yet
`CFI_2(G, g) ≇ CFI_2(G, 0)`. -/
theorem fact9_disconnected_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (g h : CFIEdge G → ZMod 2),
      ¬ G.Connected ∧
      ∑ e : CFIEdge G, g e = ∑ e : CFIEdge G, h e ∧
      ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦ by
    change Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
    infer_instance
  let e01 : CFIEdge G := ⟨(0, 1), by decide, Or.inl ⟨rfl, rfl⟩⟩
  let e23 : CFIEdge G := ⟨(2, 3), by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hedges : (Finset.univ : Finset (CFIEdge G)) = {e01, e23} := by
    ext ⟨⟨u, v⟩, hlt, hadj⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff, e01, e23]
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hlt (by decide)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hlt (by decide)
  have hne01 : e01 ≠ e23 := by intro h; simp [e01, e23] at h
  have hnotconn : ¬ G.Connected := by
    intro hconn
    rcases hconn 0 2 with ⟨p⟩
    have hstay : ∀ {u w : Fin 4}, G.Walk u w → (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) := by
      intro u w walk
      induction walk with
      | nil => intro hu; exact hu
      | @cons a b c hadj _ ih =>
        intro ha
        apply ih
        rcases ha with rfl | rfl <;>
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have h2 := hstay p (Or.inl rfl)
    simp at h2
  refine ⟨G, inferInstance, fun _ ↦ 1, fun _ ↦ 0, hnotconn, ?_, ?_⟩
  · rw [hedges, Finset.sum_pair hne01, Finset.sum_pair hne01]
    decide
  · rintro ⟨φ⟩
    have hblk : ∀ x : CFIVertex G 2, cfiBlock (φ ⟨x⟩).val = cfiBlock x := fun x ↦ by
      refine cfiBlock_eq_of_bij_preord
        { toFun := fun z ↦ (φ ⟨z⟩).val
          invFun := fun z ↦ (φ.symm ⟨z⟩).val
          left_inv := fun z ↦ congrArg CFIStruct.val (φ.symm_apply_apply ⟨z⟩)
          right_inv := fun z ↦ congrArg CFIStruct.val (φ.apply_symm_apply ⟨z⟩) }
        fun z ↦ ?_
      have h1 := φ.map_rel (n := 2) CFIRel.preord ![⟨z⟩, ⟨x⟩]
      have h2 := φ.map_rel (n := 2) CFIRel.preord ![⟨x⟩, ⟨z⟩]
      rw [cfiStruct_relMap_preord, cfiStruct_relMap_preord] at h1 h2
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h1 h2
      exact ⟨fun ⟨hzx, hxz⟩ ↦ ⟨h1.2 hzx, fun h' ↦ hxz (h2.1 h')⟩,
        fun ⟨hzx, hxz⟩ ↦ ⟨h1.1 hzx, fun h' ↦ hxz (h2.2 h')⟩⟩
    -- At degree-1 vertices `0` and `1`, the unique incident edge is `e01`, so every zero-sum
    -- vertex element has coordinate `0` on `e01`.
    have hinc0 : incidentEdges G 0 = {e01} := by
      ext e
      rw [mem_incidentEdges_iff, Finset.mem_singleton]
      have hmem : e ∈ ({e01, e23} : Finset (CFIEdge G)) := hedges ▸ Finset.mem_univ e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp [e01, e23]
    have hinc1 : incidentEdges G 1 = {e01} := by
      ext e
      rw [mem_incidentEdges_iff, Finset.mem_singleton]
      have hmem : e ∈ ({e01, e23} : Finset (CFIEdge G)) := hedges ▸ Finset.mem_univ e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp [e01, e23]
    have hdeg1_zero : ∀ (v : Fin 4) (hv : incidentEdges G v = {e01})
        (a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod 2),
          ∑ e, a e = 0 →
          a ⟨e01, by rw [hv]; exact Finset.mem_singleton_self _⟩ = 0 := by
      intro v hv a ha
      have hsing : (Finset.univ : Finset { e : CFIEdge G // e ∈ incidentEdges G v }) =
          {⟨e01, by rw [hv]; exact Finset.mem_singleton_self _⟩} := by
        ext ⟨e, he⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        rw [hv, Finset.mem_singleton] at he
        exact he
      rw [hsing, Finset.sum_singleton] at ha
      exact ha
    have hv0_eq : (φ ⟨zeroVertex G 2 0⟩).val = zeroVertex G 2 0 := by
      have hb := hblk (zeroVertex G 2 0)
      cases hval : (φ ⟨zeroVertex G 2 0⟩).val with
      | edge _ _ => rw [hval] at hb; simp [cfiBlock, zeroVertex] at hb
      | vertex v' a ha =>
        rw [hval] at hb
        simp only [cfiBlock, zeroVertex, Sum.inl.injEq] at hb
        subst hb
        congr 1
        funext ⟨e, he⟩
        have heq : e = e01 := by rw [hinc0, Finset.mem_singleton] at he; exact he
        subst heq
        exact hdeg1_zero 0 hinc0 a ha
    have hv1_eq : (φ ⟨zeroVertex G 2 1⟩).val = zeroVertex G 2 1 := by
      have hb := hblk (zeroVertex G 2 1)
      cases hval : (φ ⟨zeroVertex G 2 1⟩).val with
      | edge _ _ => rw [hval] at hb; simp [cfiBlock, zeroVertex] at hb
      | vertex v' a ha =>
        rw [hval] at hb
        simp only [cfiBlock, zeroVertex, Sum.inl.injEq] at hb
        subst hb
        congr 1
        funext ⟨e, he⟩
        have heq : e = e01 := by rw [hinc1, Finset.mem_singleton] at he; exact he
        subst heq
        exact hdeg1_zero 1 hinc1 a ha
    have hedge_val : ∀ c : ZMod 2,
        (φ ⟨.edge e01 c⟩).val = .edge e01 (edgeCoord (φ ⟨.edge e01 c⟩).val) := by
      intro c
      have hb := hblk (.edge e01 c)
      cases hval : (φ ⟨.edge e01 c⟩).val with
      | vertex _ _ _ => rw [hval] at hb; simp [cfiBlock] at hb
      | edge e' c' =>
        rw [hval] at hb
        simp only [cfiBlock, Sum.inr.injEq] at hb
        subst hb; rfl
    -- By `inc` at `0` (g = 1, h = 0), `(φ ⟨.edge e01 1⟩).val = .edge e01 0`.
    have hc1 : edgeCoord (φ ⟨.edge e01 1⟩).val = 0 := by
      have h1 := (φ.map_rel (n := 2) CFIRel.inc ![⟨zeroVertex G 2 0⟩, ⟨.edge e01 1⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at h1
      have hsrc : cfiInc (fun _ ↦ (1 : ZMod 2)) (zeroVertex G 2 0) (.edge e01 1) :=
        (cfiInc_lo_iff (fun _ ↦ 1) e01 _ _ 1).2 (zero_add 1)
      have htgt := h1 (by simpa using hsrc)
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at htgt
      rw [hv0_eq, hedge_val 1] at htgt
      change cfiInc (fun _ ↦ 0) (CFIVertex.vertex e01.1.1 _ _) _ at htgt
      rw [cfiInc_lo_iff (fun _ ↦ 0) e01 _ _ _] at htgt
      simpa using htgt.symm
    -- By `inc` at `1` (g = 1, h = 0), `(φ ⟨.edge e01 0⟩).val = .edge e01 0`.
    have hc0 : edgeCoord (φ ⟨.edge e01 0⟩).val = 0 := by
      have h1 := (φ.map_rel (n := 2) CFIRel.inc ![⟨zeroVertex G 2 1⟩, ⟨.edge e01 0⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at h1
      have hsrc : cfiInc (fun _ ↦ (1 : ZMod 2)) (zeroVertex G 2 1) (.edge e01 0) :=
        (cfiInc_hi_iff (fun _ ↦ 1) e01 _ _ 0).2 (add_zero 0)
      have htgt := h1 (by simpa using hsrc)
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at htgt
      rw [hv1_eq, hedge_val 0] at htgt
      change cfiInc (fun _ ↦ 0) (CFIVertex.vertex e01.1.2 _ _) _ at htgt
      rw [cfiInc_hi_iff (fun _ ↦ 0) e01 _ _ _] at htgt
      simpa using htgt
    have heq_img : φ ⟨.edge e01 0⟩ = φ ⟨.edge e01 1⟩ := by
      apply CFIStruct.ext
      rw [hedge_val 0, hedge_val 1, hc0, hc1]
    have h01 : (0 : ZMod 2) = 1 := by
      have h := congrArg CFIStruct.val (φ.injective heq_img)
      cases h
    exact absurd h01 (by decide)

/-! ### Theorem 12: Cohomological `2`-WL decides CFI isomorphism (Section 5.2) -/

/-- Theorem 12 (explicit fixed parameter `2 ≤ k`, general `q ≥ 1`, arbitrary finite ordered graph
`G` and labelings `g, h`): cohomological `k`-WL equivalence decides isomorphism of `ℤ_q`-CFI
structures: `CFI_q(G, g) ≡_k^ℤ CFI_q(G, h) ↔ CFI_q(G, g) ≅ CFI_q(G, h)`. -/
theorem cohomKWLEquiv_cfiStruct_iff_iso {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    (g h : CFIEdge G → ZMod q) :
    CohomKWLEquiv cfiLanguage k (CFIStruct G g) (CFIStruct G h) ↔
      Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  constructor
  · intro hcohom
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    rcases cohomKWLEquiv_iff_exists_subpresheaf.1 hcohom with ⟨S, hne, hS⟩
    rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
    -- Step 1: `BijForth` at `k ≥ 2` forces every local section of `S` to preserve `cfiBlock`.
    have hblk_sec : ∀ {U : SubsetsLE (CFIStruct G g) k} (s : S.sections U) (x : U.carrier),
        cfiBlock ((S.isoVal s) x).val = cfiBlock x.1.val := by
      intro U s x
      have hle : SubsetsLE.singleton x.1 hk1 ≤ U := SubsetsLE.singleton_le_of_mem x.2 hk1
      let s₁ : PartialIso cfiLanguage (CFIStruct G g) (CFIStruct G h)
          (SubsetsLE.singleton x.1 hk1).carrier :=
        (S.isoVal s).restrict (SubsetsLE.le_iff.1 hle)
      have hs₁ : s₁ ∈ S.sections (SubsetsLE.singleton x.1 hk1) := S.down_closed hle s.2
      have hlt : (SubsetsLE.singleton x.1 hk1).carrier.ncard < k := by
        rw [SubsetsLE.carrier_singleton, Set.ncard_singleton]
        exact lt_of_lt_of_le (by decide) hk
      rcases bijForth_iff.1 (hS _ s₁ hs₁).1 hlt with ⟨b, hb⟩
      have hs₁_val : s₁ ⟨x.1, SubsetsLE.mem_singleton x.1 hk1⟩ = (S.isoVal s) x :=
        PartialIso.restrict_apply _ _ _
      rw [← hs₁_val]
      refine cfiBlock_eq_of_bij_preord
        { toFun := fun z ↦ (b ⟨z⟩).val
          invFun := fun z ↦ (b.symm ⟨z⟩).val
          left_inv := fun z ↦ congrArg CFIStruct.val (b.symm_apply_apply ⟨z⟩)
          right_inv := fun z ↦ congrArg CFIStruct.val (b.apply_symm_apply ⟨z⟩) }
        fun z ↦ ?_
      rcases hb ⟨z⟩ with ⟨s', _, hres, hbz⟩
      have hx' : x.1 ∈ ((SubsetsLE.singleton x.1 hk1).insert ⟨z⟩ hlt).carrier :=
        (SubsetsLE.singleton x.1 hk1).mem_insert_of_mem ⟨z⟩ hlt (SubsetsLE.mem_singleton x.1 hk1)
      have hz' : (⟨z⟩ : CFIStruct G g) ∈ ((SubsetsLE.singleton x.1 hk1).insert ⟨z⟩ hlt).carrier :=
        (SubsetsLE.singleton x.1 hk1).mem_insert_self ⟨z⟩ hlt
      have hs'_x : s' ⟨x.1, hx'⟩ = s₁ ⟨x.1, SubsetsLE.mem_singleton x.1 hk1⟩ := by
        have h := congrFun (congrArg DFunLike.coe hres) ⟨x.1, SubsetsLE.mem_singleton x.1 hk1⟩
        rw [PartialIso.restrict_apply] at h
        exact h
      have h1 := s'.map_rel_iff (n := 2) CFIRel.preord ![⟨⟨z⟩, hz'⟩, ⟨x.1, hx'⟩]
      have h2 := s'.map_rel_iff (n := 2) CFIRel.preord ![⟨x.1, hx'⟩, ⟨⟨z⟩, hz'⟩]
      rw [cfiStruct_relMap_preord, cfiStruct_relMap_preord] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hs'_x, hbz] at h1 h2
      exact ⟨fun ⟨hzx, hxz⟩ ↦ ⟨h1.2 hzx, fun h' ↦ hxz (h2.1 h')⟩,
        fun ⟨hzx, hxz⟩ ↦ ⟨h1.1 hzx, fun h' ↦ hxz (h2.2 h')⟩⟩
    have hedge_sec : ∀ {U : SubsetsLE (CFIStruct G g) k} (s : S.sections U)
        (e : CFIEdge G) (c : ZMod q) (hm : (⟨.edge e c⟩ : CFIStruct G g) ∈ U.carrier),
        ((S.isoVal s) ⟨⟨.edge e c⟩, hm⟩).val =
          .edge e (edgeCoord ((S.isoVal s) ⟨⟨.edge e c⟩, hm⟩).val) := by
      intro U s e c hm
      have hb := hblk_sec s ⟨⟨.edge e c⟩, hm⟩
      cases hval : ((S.isoVal s) ⟨⟨.edge e c⟩, hm⟩).val with
      | vertex _ _ _ => rw [hval] at hb; simp [cfiBlock] at hb
      | edge e' c' =>
        rw [hval] at hb
        simp only [cfiBlock, Sum.inr.injEq] at hb
        subst hb; rfl
    -- Step 2: Extract a unit-sum `ℤ`-linear global section `r` extending the empty section `sε`.
    have hbot : SubsetsLE.empty ≤ U₀ := SubsetsLE.bot_eq_empty ▸ bot_le
    let sε : PartialIso cfiLanguage (CFIStruct G g) (CFIStruct G h) SubsetsLE.empty.carrier :=
      (s₀ : PartialIso cfiLanguage (CFIStruct G g) (CFIStruct G h) U₀.carrier).restrict
        (SubsetsLE.le_iff.1 hbot)
    have hsε : sε ∈ S.sections SubsetsLE.empty := S.down_closed hbot hs₀
    rcases zExt_iff.1 (zBext_iff.1 (hS SubsetsLE.empty sε hsε).2).1 with ⟨_, r, hr⟩
    have hsum1 : ∀ U : SubsetsLE (CFIStruct G g) k, (r.val U).sum (fun _ α ↦ α) = 1 :=
      r.sum_eq_one_of_single hr
    -- Step 3: Average edge shifts `d_at e a` and prove constancy in `a` via `cyc` on pairs.
    let dAt (e : CFIEdge G) (a : ZMod q) : ZMod q :=
      (r.val (SubsetsLE.singleton ⟨.edge e a⟩ hk1)).sum fun s α ↦
        α • (edgeCoord ((S.isoVal s) ⟨⟨.edge e a⟩, SubsetsLE.mem_singleton _ hk1⟩).val - a)
    have hdAt_eval : ∀ (U : SubsetsLE (CFIStruct G g) k) (e : CFIEdge G) (a : ZMod q)
        (hm : (⟨.edge e a⟩ : CFIStruct G g) ∈ U.carrier),
        dAt e a = (r.val U).sum fun s α ↦
          α • (edgeCoord ((S.isoVal s) ⟨⟨.edge e a⟩, hm⟩).val - a) := by
      intro U e a hm
      have hle : SubsetsLE.singleton ⟨.edge e a⟩ hk1 ≤ U := SubsetsLE.singleton_le_of_mem hm hk1
      have h1 := r.sum_eval_restrict hle
        (fun s ↦ edgeCoord ((S.isoVal s) ⟨⟨.edge e a⟩, SubsetsLE.mem_singleton _ hk1⟩).val - a)
      refine h1.trans (Finsupp.sum_congr fun s _ ↦ ?_)
      rw [S.isoVal_restrictMap hle s, PartialIso.restrict_apply]
    have hdAt_const : ∀ (e : CFIEdge G) (a : ZMod q), dAt e a = dAt e 0 := by
      intro e a
      have hstep : ∀ c : ZMod q, dAt e (c + 1) = dAt e c := by
        intro c
        let U := SubsetsLE.pair (⟨.edge e c⟩ : CFIStruct G g) ⟨.edge e (c + 1)⟩ hk
        have hm1 : (⟨.edge e c⟩ : CFIStruct G g) ∈ U.carrier := SubsetsLE.mem_pair_left _ _ hk
        have hm2 : (⟨.edge e (c + 1)⟩ : CFIStruct G g) ∈ U.carrier :=
          SubsetsLE.mem_pair_right _ _ hk
        rw [hdAt_eval U e (c + 1) hm2, hdAt_eval U e c hm1]
        refine Finsupp.sum_congr fun s _ ↦ ?_
        congr 1
        have hcyc := ((S.isoVal s).map_rel_iff (n := 2) CFIRel.cyc ![⟨⟨.edge e c⟩, hm1⟩,
          ⟨⟨.edge e (c + 1)⟩, hm2⟩]).2
        rw [cfiStruct_relMap_cyc, cfiStruct_relMap_cyc] at hcyc
        have hsrc : cfiCyc (.edge e c) (.edge e (c + 1)) := ⟨e, c, rfl, rfl⟩
        have htgt := hcyc (by simpa using hsrc)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htgt
        rw [hedge_sec s e c hm1, hedge_sec s e (c + 1) hm2] at htgt
        rcases htgt with ⟨e', c', h1, h2⟩
        injection h1 with _ hc1
        injection h2 with _ hc2
        have heq : edgeCoord ((S.isoVal s) ⟨⟨.edge e (c + 1)⟩, hm2⟩).val =
            edgeCoord ((S.isoVal s) ⟨⟨.edge e c⟩, hm1⟩).val + 1 :=
          hc2.trans (congrArg (· + 1) hc1.symm)
        rw [heq]
        exact add_sub_add_right_eq_sub _ _ 1
      have hnat : ∀ n : ℕ, dAt e (n : ZMod q) = dAt e 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, hstep (n : ZMod q), ih]
      have ha := hnat a.val
      rwa [ZMod.natCast_zmod_val] at ha
    let dShift : CFIEdge G → ZMod q := fun e ↦ dAt e 0
    -- Step 4: Average vertex shifts `bShift v` over `{zeroVertex G q v}`.
    let bShift : ∀ v : V, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q := fun v e ↦
      (r.val (SubsetsLE.singleton ⟨zeroVertex G q v⟩ hk1)).sum fun s α ↦
        α • vertexCoord v e ((S.isoVal s) ⟨⟨zeroVertex G q v⟩, SubsetsLE.mem_singleton _ hk1⟩).val
    have hbShift_eval : ∀ (U : SubsetsLE (CFIStruct G g) k) (v : V)
        (e : { e : CFIEdge G // e ∈ incidentEdges G v })
        (hm : (⟨zeroVertex G q v⟩ : CFIStruct G g) ∈ U.carrier),
        bShift v e = (r.val U).sum fun s α ↦
          α • vertexCoord v e ((S.isoVal s) ⟨⟨zeroVertex G q v⟩, hm⟩).val := by
      intro U v e hm
      have hle : SubsetsLE.singleton ⟨zeroVertex G q v⟩ hk1 ≤ U :=
        SubsetsLE.singleton_le_of_mem hm hk1
      have h1 := r.sum_eval_restrict hle
        (fun s ↦ vertexCoord v e
          ((S.isoVal s) ⟨⟨zeroVertex G q v⟩, SubsetsLE.mem_singleton _ hk1⟩).val)
      refine h1.trans (Finsupp.sum_congr fun s _ ↦ ?_)
      rw [S.isoVal_restrictMap hle s, PartialIso.restrict_apply]
    have hb_sum : ∀ v : V, ∑ e, bShift v e = 0 := by
      intro v
      dsimp only [bShift]
      simp_rw [Finsupp.sum]
      rw [Finset.sum_comm]
      have hzero : ∀ s ∈ (r.val (SubsetsLE.singleton ⟨zeroVertex G q v⟩ hk1)).support,
          (∑ e : { e : CFIEdge G // e ∈ incidentEdges G v },
            (r.val (SubsetsLE.singleton ⟨zeroVertex G q v⟩ hk1) s) •
              vertexCoord v e
                ((S.isoVal s) ⟨⟨zeroVertex G q v⟩, SubsetsLE.mem_singleton _ hk1⟩).val) = 0 := by
        intro s _
        rw [← zsmul_finset_sum_zmod, sum_vertexCoord_eq_zero, smul_zero]
      exact Finset.sum_eq_zero hzero
    -- Step 5: Verify the lower and upper endpoint equations via `inc` on size-2 pairs.
    have hLo : ∀ e : CFIEdge G,
        bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ + h e = g e + dShift e := by
      intro e
      let U := SubsetsLE.pair (⟨zeroVertex G q e.1.1⟩ : CFIStruct G g) ⟨.edge e (g e)⟩ hk
      have hmv : (⟨zeroVertex G q e.1.1⟩ : CFIStruct G g) ∈ U.carrier :=
        SubsetsLE.mem_pair_left _ _ hk
      have hme : (⟨.edge e (g e)⟩ : CFIStruct G g) ∈ U.carrier :=
        SubsetsLE.mem_pair_right _ _ hk
      rw [hbShift_eval U e.1.1 ⟨e, mem_incidentEdges_lo e⟩ hmv]
      have hd_eq : dShift e = (r.val U).sum fun s α ↦
          α • (edgeCoord ((S.isoVal s) ⟨⟨.edge e (g e)⟩, hme⟩).val - g e) := by
        dsimp only [dShift]
        rw [← hdAt_const e (g e), hdAt_eval U e (g e) hme]
      rw [hd_eq]
      have h1_rhs : ∀ c : ZMod q, ((r.val U).sum fun _ α ↦ α • c) = c := fun c ↦ by
        rw [Finsupp.sum, finset_sum_zsmul_zmod]
        have hs : (∑ a ∈ (r.val U).support, (r.val U) a) = 1 := hsum1 U
        rw [hs, one_zsmul]
      rw [← h1_rhs (h e)]
      conv_rhs => enter [1]; rw [← h1_rhs (g e)]
      simp_rw [Finsupp.sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← zsmul_add, ← zsmul_add]
      congr 1
      have hinc := ((S.isoVal s).map_rel_iff (n := 2) CFIRel.inc
        ![⟨⟨zeroVertex G q e.1.1⟩, hmv⟩, ⟨⟨.edge e (g e)⟩, hme⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at hinc
      have hsrc : cfiInc g (zeroVertex G q e.1.1) (.edge e (g e)) :=
        (cfiInc_lo_iff g e _ _ (g e)).2 (zero_add (g e))
      have htgt := hinc (by simpa using hsrc)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htgt
      have hbv := hblk_sec s ⟨⟨zeroVertex G q e.1.1⟩, hmv⟩
      cases hval : ((S.isoVal s) ⟨⟨zeroVertex G q e.1.1⟩, hmv⟩).val with
      | edge _ _ => rw [hval] at hbv; simp [cfiBlock, zeroVertex] at hbv
      | vertex v' a ha =>
        rw [hval] at hbv
        simp only [cfiBlock, zeroVertex, Sum.inl.injEq] at hbv
        subst hbv
        rw [hval, hedge_sec s e (g e) hme, cfiInc_lo_iff h e a ha] at htgt
        simp only [vertexCoord, ↓reduceDIte]
        rw [htgt, add_sub_cancel]
    have hHi : ∀ e : CFIEdge G,
        bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ + dShift e = 0 := by
      intro e
      let U := SubsetsLE.pair (⟨zeroVertex G q e.1.2⟩ : CFIStruct G g) ⟨.edge e 0⟩ hk
      have hmv : (⟨zeroVertex G q e.1.2⟩ : CFIStruct G g) ∈ U.carrier :=
        SubsetsLE.mem_pair_left _ _ hk
      have hme : (⟨.edge e 0⟩ : CFIStruct G g) ∈ U.carrier :=
        SubsetsLE.mem_pair_right _ _ hk
      rw [hbShift_eval U e.1.2 ⟨e, mem_incidentEdges_hi e⟩ hmv]
      have hd_eq : dShift e = (r.val U).sum fun s α ↦
          α • (edgeCoord ((S.isoVal s) ⟨⟨.edge e 0⟩, hme⟩).val - 0) :=
        hdAt_eval U e 0 hme
      rw [hd_eq]
      simp_rw [Finsupp.sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← zsmul_add, sub_zero]
      have hinc := ((S.isoVal s).map_rel_iff (n := 2) CFIRel.inc
        ![⟨⟨zeroVertex G q e.1.2⟩, hmv⟩, ⟨⟨.edge e 0⟩, hme⟩]).2
      rw [cfiStruct_relMap_inc, cfiStruct_relMap_inc] at hinc
      have hsrc : cfiInc g (zeroVertex G q e.1.2) (.edge e 0) :=
        (cfiInc_hi_iff g e _ _ 0).2 (add_zero 0)
      have htgt := hinc (by simpa using hsrc)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htgt
      have hbv := hblk_sec s ⟨⟨zeroVertex G q e.1.2⟩, hmv⟩
      cases hval : ((S.isoVal s) ⟨⟨zeroVertex G q e.1.2⟩, hmv⟩).val with
      | edge _ _ => rw [hval] at hbv; simp [cfiBlock, zeroVertex] at hbv
      | vertex v' a ha =>
        rw [hval] at hbv
        simp only [cfiBlock, zeroVertex, Sum.inl.injEq] at hbv
        subst hbv
        rw [hval, hedge_sec s e 0 hme, cfiInc_hi_iff h e a ha] at htgt
        simp only [vertexCoord, ↓reduceDIte]
        rw [htgt, smul_zero]
    exact ⟨cfiShiftIso bShift hb_sum dShift hLo hHi⟩
  · exact cohomKWLEquiv_of_equiv

/-- Theorem 12 (Section 5.2): There is a fixed `k` (namely `k = 2`) such that for any `q ≥ 1`,
any finite linearly ordered simple graph `G`, and any `g, h : CFIEdge G → ZMod q` with
`HasCFIProperty g` (`∑ e, g e = 0`),
`CFI_q(G, g) ≡_k^ℤ CFI_q(G, h) ↔ CFI_q(G, g) ≅ CFI_q(G, h)`. -/
theorem exists_k_cohomKWLEquiv_cfiStruct_iff_iso :
    ∃ k : ℕ, ∀ {V : Type w} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (q : ℕ) [NeZero q] (g h : CFIEdge G → ZMod q),
      HasCFIProperty g →
      (CohomKWLEquiv cfiLanguage k (CFIStruct G g) (CFIStruct G h) ↔
        Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h)) :=
  ⟨2, fun _ _ _ _ _ _ _ ↦ cohomKWLEquiv_cfiStruct_iff_iso le_rfl _ _⟩

/-- Direct corollary of Fact 9 and Theorem 12 (Section 5.2): on any connected ordered graph `G`
and any modulus `q ≥ 1` (in particular `q = 2^m`), the CFI property `∑ g = 0` is closed under
cohomological `2`-WL equivalence `≡_2^ℤ`. -/
theorem hasCFIProperty_of_cohomKWLEquiv {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q] (hconn : G.Connected)
    {g h : CFIEdge G → ZMod q} (hg : HasCFIProperty g)
    (heq : CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h)) :
    HasCFIProperty h := by
  have hiso := (cohomKWLEquiv_cfiStruct_iff_iso le_rfl g h).1 heq
  have hsum := (nonempty_equiv_cfiStruct_iff_sum_eq hconn g h).1 hiso
  rw [hasCFIProperty_iff] at hg ⊢
  exact hsum.symm.trans hg


attribute [nolint defsWithUnderscore]
  CFIEdge CFIStruct.val HasCFIProperty cfiBlock cfiCyc cfiEdgeEquivEdgeSet cfiInc cfiLanguage
  cfiLanguageStructure cfiPreord cfiShiftIso incidentEdges instDecidableEqCFIRel
  instFintypeCFIStructOfNeZeroNat instFintypeCFIVertexOfNeZeroNat mkCFIEdge singleLoShift
  stepShift zeroVertex

end Papers.lipics_mfcs_2022_75
