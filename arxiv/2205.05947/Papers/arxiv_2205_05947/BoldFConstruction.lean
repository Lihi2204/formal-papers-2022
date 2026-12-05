module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05947.SevastianovColoring

import Mathlib.Tactic.FinCases

/-!
# Construction and Interval-Coloring Gluing Equivalence for `${\bf F}(k, d)$`

Formalizes the multi-gadget graph `boldF k d` (`${\bf F}(k, d)$`) formed by identifying the `j`-th
pendant edge of `F_0 = F(k, 3 k^2 d + 1)` with the unique pendant edge of `F_j = F(1, 2 j d k + 1)`
in reversed orientation for each `j ∈ {1, ..., k}`, proves its induced subgraph embeddings,
connectedness, nonemptiness, and bipartiteness, and establishes the restriction and gluing
equivalence for `ℤ`-valued interval edge colorings across `F_0, F_1, ..., F_k`.

## Main declarations

- `Papers.arxiv_2205_05947.boldFD0`, `boldFT0`, `boldFDj`, `boldFTj`: degree-offset and span
  parameters for `F_0` and `F_j` (`T = D + 25`), together with arithmetic bounds and parity lemmas
  (`boldFD0_add_twentyFive`, `le_boldFD0`, `even_boldFD0_of_even`, `boldFDj_add_twentyFive`,
  `one_le_boldFDj`, `even_boldFDj`).
- `Papers.arxiv_2205_05947.BoldFSubVertex`, `BoldFVertex`, `boldFEmb0`, `boldFEmbJ`, `boldF`,
  `boldFGraphEmb0`, `boldFGraphEmbJ`: finite vertex types, reversed-pendant vertex embeddings,
  graph union `boldF k d` with `DecidableRel` adjacency, and induced subgraph embeddings (`↪g`).
- `Papers.arxiv_2205_05947.connected_boldF`, `boldF_ne_bot`, `isBipartite_boldF`: structural
  properties of `boldF k d`.
- `Papers.arxiv_2205_05947.isIntIntervalEdgeColoring_pullback_boldF0`,
  `isIntIntervalEdgeColoring_pullback_boldFJ`, `pullback_boldFJ_pendant_eq`,
  `range_boldF_eq_union`, `exists_glued_boldF_coloring`: restriction and gluing API for
  `ℤ`-interval colorings of `boldF k d`.

## Source correspondence

Formalizes the Section 3.2 construction of `${\bf F}(k, d)` and the restriction/gluing step of
Lemma `\label{F}` in `arXiv:2205.05947v1`
(`Interval-thickness-2022-5-12.tex`, lines 349–378).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 1. Gadget Parameters and Arithmetic Properties -/

/-- Degree-offset parameter `D_0 = 3 k^2 d - 24` for the base gadget `F_0 = F(k, T_0)`. -/
@[expose] def boldFD0 (k d : ℕ) : ℕ := 3 * k ^ 2 * d - 24

/-- Definitional expansion of `boldFD0`. -/
lemma boldFD0_def (k d : ℕ) : boldFD0 k d = 3 * k ^ 2 * d - 24 := rfl

/-- Span parameter `T_0 = 3 k^2 d + 1` for the base gadget `F_0 = F(k, T_0)`. -/
@[expose] def boldFT0 (k d : ℕ) : ℕ := 3 * k ^ 2 * d + 1

/-- Definitional expansion of `boldFT0`. -/
lemma boldFT0_def (k d : ℕ) : boldFT0 k d = 3 * k ^ 2 * d + 1 := rfl

/-- Degree-offset parameter `D_j = 2 (j + 1) d k - 24` for the `j`-th branch gadget
`F_j = F(1, T_j)` (`j : Fin k` corresponding to `1`-indexed `j.val + 1`). -/
@[expose] def boldFDj (k d : ℕ) (j : Fin k) : ℕ := 2 * (j.val + 1) * d * k - 24

/-- Definitional expansion of `boldFDj`. -/
lemma boldFDj_def (k d : ℕ) (j : Fin k) : boldFDj k d j = 2 * (j.val + 1) * d * k - 24 := rfl

/-- Span parameter `T_j = 2 (j + 1) d k + 1` for the `j`-th branch gadget `F_j = F(1, T_j)`. -/
@[expose] def boldFTj (k d : ℕ) (j : Fin k) : ℕ := 2 * (j.val + 1) * d * k + 1

/-- Definitional expansion of `boldFTj`. -/
lemma boldFTj_def (k d : ℕ) (j : Fin k) : boldFTj k d j = 2 * (j.val + 1) * d * k + 1 := rfl

/-- Relation `D_0 + 25 = T_0` when `1 ≤ k` and `24 ≤ d`. -/
theorem boldFD0_add_twentyFive {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) :
    boldFD0 k d + 25 = boldFT0 k d := by
  have hprod : 72 ≤ 3 * k ^ 2 * d :=
    calc 72 = 3 * 1 * 24 := by norm_num
      _ ≤ 3 * k ^ 2 * d := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.one_le_pow 2 k hk)) hd
  rw [boldFD0_def, boldFT0_def]; omega

/-- Bound `k ≤ D_0` when `24 ≤ d`. -/
theorem le_boldFD0 {k d : ℕ} (hd : 24 ≤ d) : k ≤ boldFD0 k d := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Nat.zero_le _
  · have hk2 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hk0)
    have hprod : 72 * k ≤ 3 * k ^ 2 * d :=
      calc 72 * k = 3 * k * 24 := by ring
        _ ≤ 3 * k ^ 2 * d := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk2) hd
    rw [boldFD0_def]; omega

/-- Whenever `d` is even, `boldFD0 k d` is even. -/
theorem even_boldFD0_of_even {k d : ℕ} (hd : Even d) : Even (boldFD0 k d) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hd
  rw [boldFD0_def, even_iff_two_dvd]
  exact ⟨3 * k ^ 2 * m - 12, by rw [Nat.mul_sub_left_distrib]; ring_nf⟩

private lemma fortyEight_le_branch_prod {k d : ℕ} (hd : 24 ≤ d) (j : Fin k) :
    48 ≤ 2 * (j.val + 1) * d * k :=
  calc 48 = 2 * 1 * 24 * 1 := by norm_num
    _ ≤ 2 * (j.val + 1) * d * k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_pos _)) hd)
        (Nat.one_le_of_lt j.isLt)

/-- Relation `D_j + 25 = T_j` when `24 ≤ d`. -/
theorem boldFDj_add_twentyFive {k d : ℕ} (hd : 24 ≤ d) (j : Fin k) :
    boldFDj k d j + 25 = boldFTj k d j := by
  have := fortyEight_le_branch_prod hd j
  rw [boldFDj_def, boldFTj_def]; omega

/-- Bound `1 ≤ D_j` when `24 ≤ d`. -/
theorem one_le_boldFDj {k d : ℕ} (hd : 24 ≤ d) (j : Fin k) : 1 ≤ boldFDj k d j := by
  have := fortyEight_le_branch_prod hd j
  rw [boldFDj_def]; omega

/-- Every `boldFDj k d j` is unconditionally even. -/
theorem even_boldFDj {k d : ℕ} (j : Fin k) : Even (boldFDj k d j) := by
  rw [boldFDj_def, even_iff_two_dvd]
  exact ⟨(j.val + 1) * d * k - 12, by rw [Nat.mul_sub_left_distrib]; ring_nf⟩

/-! ### 2. Vertex Types, Embeddings, and Simple Graph `boldF k d` -/

/-- The 12 non-pendant vertex constructors of a single-pendant gadget `SevastianovVertex 1 D`
(omitting `.u` and `.Ud _`, which are identified with `.Ud j` and `.u` of `F_0`). -/
inductive BoldFSubVertex (D : ℕ) : Type
  /-- Top hub vertex `v`. -/ | v
  /-- Central partner vertex `v'`. -/ | v'
  /-- Left partner vertex `v_l`. -/ | vl
  /-- Right partner vertex `v_r`. -/ | vr
  /-- Left bridge vertex `w_l`. -/ | wl
  /-- Right bridge vertex `w_r`. -/ | wr
  /-- Subdivision vertex `x`. -/ | x
  /-- Lower-right partner vertex `u_r`. -/ | ur
  /-- Vertex `i` in `V_0`. -/ | V0 (i : Fin (D + 12))
  /-- Vertex `i` in `V_l`. -/ | Vl (i : Fin 7)
  /-- Vertex `i` in `V_r`. -/ | Vr (i : Fin 7)
  /-- Vertex `i` in `U_r`. -/ | Ur (i : Fin (D - 1 + 2))
  deriving DecidableEq

/-- Canonical equivalence decomposing `BoldFSubVertex D` as a finite sum of `Fin` types. -/
def boldFSubVertexEquiv (D : ℕ) :
    BoldFSubVertex D ≃
      Fin 8 ⊕ Fin (D + 12) ⊕ Fin 7 ⊕ Fin 7 ⊕ Fin (D - 1 + 2) where
  toFun
    | .v => .inl 0 | .v' => .inl 1 | .vl => .inl 2 | .vr => .inl 3
    | .wl => .inl 4 | .wr => .inl 5 | .x => .inl 6 | .ur => .inl 7
    | .V0 i => .inr (.inl i) | .Vl i => .inr (.inr (.inl i))
    | .Vr i => .inr (.inr (.inr (.inl i))) | .Ur i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl m =>
      match m with
      | ⟨0, _⟩ => .v | ⟨1, _⟩ => .v' | ⟨2, _⟩ => .vl | ⟨3, _⟩ => .vr
      | ⟨4, _⟩ => .wl | ⟨5, _⟩ => .wr | ⟨6, _⟩ => .x | ⟨7, _⟩ => .ur
      | ⟨_ + 8, h⟩ => absurd h (by omega)
    | .inr (.inl i) => .V0 i | .inr (.inr (.inl i)) => .Vl i
    | .inr (.inr (.inr (.inl i))) => .Vr i | .inr (.inr (.inr (.inr i))) => .Ur i
  left_inv z := by cases z <;> rfl
  right_inv s := by
    rcases s with m | i | i | i | i
    · fin_cases m <;> rfl
    all_goals rfl

/-- Explicit `Fintype` instance on `BoldFSubVertex D`. -/
instance instFintypeBoldFSubVertex (D : ℕ) : Fintype (BoldFSubVertex D) :=
  Fintype.ofEquiv _ (boldFSubVertexEquiv D).symm

/-- Vertex type of `boldF k d`, consisting of the vertices of the base gadget `F_0` together with
the non-pendant internal vertices of each branch gadget `F_j` (`j : Fin k`). -/
inductive BoldFVertex (k d : ℕ) : Type
  /-- A vertex of the base gadget `F_0 = sevastianovF k (boldFD0 k d)`. -/
  | base (z : SevastianovVertex k (boldFD0 k d))
  /-- An internal non-pendant vertex of the `j`-th branch gadget `F_j`. -/
  | branch (j : Fin k) (z : BoldFSubVertex (boldFDj k d j))
  deriving DecidableEq

/-- Canonical equivalence decomposing `BoldFVertex k d` as a disjoint sum over `F_0` and the
branch interiors. -/
def boldFVertexEquiv (k d : ℕ) :
    BoldFVertex k d ≃
      SevastianovVertex k (boldFD0 k d) ⊕
        (j : Fin k) × BoldFSubVertex (boldFDj k d j) where
  toFun
    | .base z => .inl z
    | .branch j z => .inr ⟨j, z⟩
  invFun
    | .inl z => .base z
    | .inr ⟨j, z⟩ => .branch j z
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with z | ⟨j, z⟩ <;> rfl

/-- Explicit `Fintype` instance on `BoldFVertex k d`. -/
instance instFintypeBoldFVertex (k d : ℕ) : Fintype (BoldFVertex k d) :=
  Fintype.ofEquiv _ (boldFVertexEquiv k d).symm

private def subToSev {D : ℕ} : BoldFSubVertex D → SevastianovVertex 1 D
  | .v => .v | .v' => .v' | .vl => .vl | .vr => .vr
  | .wl => .wl | .wr => .wr | .x => .x | .ur => .ur
  | .V0 i => .V0 i | .Vl i => .Vl i | .Vr i => .Vr i | .Ur i => .Ur i

private lemma subToSev_ne_u {D : ℕ} (s : BoldFSubVertex D) : subToSev s ≠ .u := by
  cases s <;> simp [subToSev]

private lemma subToSev_ne_Ud {D : ℕ} (s : BoldFSubVertex D) (i : Fin 1) :
    subToSev s ≠ .Ud i := by
  cases s <;> simp [subToSev]

private lemma sev_one_cases {D : ℕ} (z : SevastianovVertex 1 D) :
    z = .u ∨ z = .Ud ⟨0, Nat.one_pos⟩ ∨ ∃ s : BoldFSubVertex D, z = subToSev s := by
  cases z with
  | u => exact .inl rfl
  | Ud i => exact .inr (.inl (congrArg SevastianovVertex.Ud (Fin.ext (by omega))))
  | v => exact .inr (.inr ⟨.v, rfl⟩) | v' => exact .inr (.inr ⟨.v', rfl⟩)
  | vl => exact .inr (.inr ⟨.vl, rfl⟩) | vr => exact .inr (.inr ⟨.vr, rfl⟩)
  | wl => exact .inr (.inr ⟨.wl, rfl⟩) | wr => exact .inr (.inr ⟨.wr, rfl⟩)
  | x => exact .inr (.inr ⟨.x, rfl⟩) | ur => exact .inr (.inr ⟨.ur, rfl⟩)
  | V0 i => exact .inr (.inr ⟨.V0 i, rfl⟩) | Vl i => exact .inr (.inr ⟨.Vl i, rfl⟩)
  | Vr i => exact .inr (.inr ⟨.Vr i, rfl⟩) | Ur i => exact .inr (.inr ⟨.Ur i, rfl⟩)

/-- Injective vertex embedding of the base gadget `F_0` into `BoldFVertex k d`. -/
def boldFEmb0 (k d : ℕ) : SevastianovVertex k (boldFD0 k d) ↪ BoldFVertex k d where
  toFun := BoldFVertex.base
  inj' _ _ h := BoldFVertex.base.inj h

/-- Evaluation of `boldFEmb0` on a vertex `z`. -/
@[simp] theorem boldFEmb0_apply (k d : ℕ) (z : SevastianovVertex k (boldFD0 k d)) :
    boldFEmb0 k d z = .base z := by rfl

private def embJFun (k d : ℕ) (j : Fin k) :
    SevastianovVertex 1 (boldFDj k d j) → BoldFVertex k d
  | .u => .base (.Ud j)
  | .Ud _ => .base .u
  | .v => .branch j .v | .v' => .branch j .v' | .vl => .branch j .vl | .vr => .branch j .vr
  | .wl => .branch j .wl | .wr => .branch j .wr | .x => .branch j .x | .ur => .branch j .ur
  | .V0 i => .branch j (.V0 i) | .Vl i => .branch j (.Vl i)
  | .Vr i => .branch j (.Vr i) | .Ur i => .branch j (.Ur i)

private lemma embJFun_subToSev (k d : ℕ) (j : Fin k) (s : BoldFSubVertex (boldFDj k d j)) :
    embJFun k d j (subToSev s) = .branch j s := by
  cases s <;> rfl

private lemma embJFun_injective (k d : ℕ) (j : Fin k) :
    Function.Injective (embJFun k d j) := by
  intro z₁ z₂ h
  rcases sev_one_cases z₁ with rfl | rfl | ⟨s₁, rfl⟩ <;>
    rcases sev_one_cases z₂ with rfl | rfl | ⟨s₂, rfl⟩ <;>
    try rw [embJFun_subToSev] at h
  all_goals try rw [embJFun_subToSev] at h
  all_goals cases h
  all_goals rfl

/-- Injective vertex embedding of the `j`-th branch gadget `F_j = sevastianovF 1 (boldFDj k d j)`
into `BoldFVertex k d`, identifying `.u` of `F_j` with `.Ud j` of `F_0` and `.Ud 0` of `F_j`
with `.u` of `F_0`. -/
def boldFEmbJ (k d : ℕ) (j : Fin k) :
    SevastianovVertex 1 (boldFDj k d j) ↪ BoldFVertex k d where
  toFun := embJFun k d j
  inj' := embJFun_injective k d j

section EmbJSimp

variable (k d : ℕ) (j : Fin k)

/-- `boldFEmbJ` maps `.u` to `.base (.Ud j)`. -/
@[simp] theorem boldFEmbJ_u : boldFEmbJ k d j .u = .base (.Ud j) := by rfl
/-- `boldFEmbJ` maps `.Ud i` to `.base .u`. -/
@[simp] theorem boldFEmbJ_Ud (i : Fin 1) : boldFEmbJ k d j (.Ud i) = .base .u := by rfl
/-- `boldFEmbJ` maps `.v` to `.branch j .v`. -/
@[simp] theorem boldFEmbJ_v : boldFEmbJ k d j .v = .branch j .v := by rfl
/-- `boldFEmbJ` maps `.v'` to `.branch j .v'`. -/
@[simp] theorem boldFEmbJ_v' : boldFEmbJ k d j .v' = .branch j .v' := by rfl
/-- `boldFEmbJ` maps `.vl` to `.branch j .vl`. -/
@[simp] theorem boldFEmbJ_vl : boldFEmbJ k d j .vl = .branch j .vl := by rfl
/-- `boldFEmbJ` maps `.vr` to `.branch j .vr`. -/
@[simp] theorem boldFEmbJ_vr : boldFEmbJ k d j .vr = .branch j .vr := by rfl
/-- `boldFEmbJ` maps `.wl` to `.branch j .wl`. -/
@[simp] theorem boldFEmbJ_wl : boldFEmbJ k d j .wl = .branch j .wl := by rfl
/-- `boldFEmbJ` maps `.wr` to `.branch j .wr`. -/
@[simp] theorem boldFEmbJ_wr : boldFEmbJ k d j .wr = .branch j .wr := by rfl
/-- `boldFEmbJ` maps `.x` to `.branch j .x`. -/
@[simp] theorem boldFEmbJ_x : boldFEmbJ k d j .x = .branch j .x := by rfl
/-- `boldFEmbJ` maps `.ur` to `.branch j .ur`. -/
@[simp] theorem boldFEmbJ_ur : boldFEmbJ k d j .ur = .branch j .ur := by rfl
/-- `boldFEmbJ` maps `.V0 i` to `.branch j (.V0 i)`. -/
@[simp] theorem boldFEmbJ_V0 (i : Fin (boldFDj k d j + 12)) :
    boldFEmbJ k d j (.V0 i) = .branch j (.V0 i) := by rfl
/-- `boldFEmbJ` maps `.Vl i` to `.branch j (.Vl i)`. -/
@[simp] theorem boldFEmbJ_Vl (i : Fin 7) : boldFEmbJ k d j (.Vl i) = .branch j (.Vl i) := by rfl
/-- `boldFEmbJ` maps `.Vr i` to `.branch j (.Vr i)`. -/
@[simp] theorem boldFEmbJ_Vr (i : Fin 7) : boldFEmbJ k d j (.Vr i) = .branch j (.Vr i) := by rfl
/-- `boldFEmbJ` maps `.Ur i` to `.branch j (.Ur i)`. -/
@[simp] theorem boldFEmbJ_Ur (i : Fin (boldFDj k d j - 1 + 2)) :
    boldFEmbJ k d j (.Ur i) = .branch j (.Ur i) := by rfl

end EmbJSimp

private lemma boldFEmbJ_subToSev (k d : ℕ) (j : Fin k) (s : BoldFSubVertex (boldFDj k d j)) :
    boldFEmbJ k d j (subToSev s) = .branch j s :=
  embJFun_subToSev k d j s

private lemma boldFEmbJ_eq_base_iff {k d : ℕ} {j : Fin k}
    {z : SevastianovVertex 1 (boldFDj k d j)} {w : SevastianovVertex k (boldFD0 k d)} :
    boldFEmbJ k d j z = .base w ↔
      (z = .u ∧ w = .Ud j) ∨ (z = .Ud ⟨0, Nat.one_pos⟩ ∧ w = .u) := by
  rcases sev_one_cases z with rfl | rfl | ⟨s, rfl⟩
  · simp [eq_comm]
  · simp [eq_comm]
  · rw [boldFEmbJ_subToSev]; simp [subToSev_ne_u, subToSev_ne_Ud]

private lemma boldFEmbJ_eq_branch_iff {k d : ℕ} {j j' : Fin k}
    {z : SevastianovVertex 1 (boldFDj k d j)} {s : BoldFSubVertex (boldFDj k d j')} :
    boldFEmbJ k d j z = .branch j' s ↔
      ∃ hj : j = j', z = subToSev (hj ▸ s) := by
  constructor
  · intro h
    rcases sev_one_cases z with rfl | rfl | ⟨s₀, rfl⟩
    · simp at h
    · simp at h
    · rw [boldFEmbJ_subToSev] at h
      obtain ⟨hj, hs⟩ := BoldFVertex.branch.inj h
      cases hj
      exact ⟨rfl, congrArg subToSev (eq_of_heq hs)⟩
  · rintro ⟨rfl, rfl⟩
    exact boldFEmbJ_subToSev k d j s

/-- The simple graph `boldF k d`, defined as the graph union of the embedded base gadget `F_0`
and all `k` embedded branch gadgets `F_j` (`j : Fin k`). -/
def boldF (k d : ℕ) : SimpleGraph (BoldFVertex k d) :=
  (sevastianovF k (boldFD0 k d)).map (boldFEmb0 k d) ⊔
    ⨆ j : Fin k, (sevastianovF 1 (boldFDj k d j)).map (boldFEmbJ k d j)

/-- Definitional expansion of `boldF`. -/
lemma boldF_def (k d : ℕ) :
    boldF k d =
      (sevastianovF k (boldFD0 k d)).map (boldFEmb0 k d) ⊔
        ⨆ j : Fin k, (sevastianovF 1 (boldFDj k d j)).map (boldFEmbJ k d j) := by rfl

private lemma boldF_adj_iff_exists {k d : ℕ} {a b : BoldFVertex k d} :
    (boldF k d).Adj a b ↔
      (∃ z₁ z₂ : SevastianovVertex k (boldFD0 k d),
        (sevastianovF k (boldFD0 k d)).Adj z₁ z₂ ∧
          boldFEmb0 k d z₁ = a ∧ boldFEmb0 k d z₂ = b) ∨
      ∃ j : Fin k, ∃ z₁ z₂ : SevastianovVertex 1 (boldFDj k d j),
        (sevastianovF 1 (boldFDj k d j)).Adj z₁ z₂ ∧
          boldFEmbJ k d j z₁ = a ∧ boldFEmbJ k d j z₂ = b := by
  rw [boldF_def, sup_adj, iSup_adj]; simp only [map_adj]

/-- Explicit decidability of adjacency in `boldF k d`. -/
instance instDecidableRelBoldFAdj (k d : ℕ) : DecidableRel (boldF k d).Adj :=
  fun a b ↦ decidable_of_iff
    ((∃ z₁ z₂ : SevastianovVertex k (boldFD0 k d),
      (sevastianovF k (boldFD0 k d)).Adj z₁ z₂ ∧
        boldFEmb0 k d z₁ = a ∧ boldFEmb0 k d z₂ = b) ∨
    ∃ j : Fin k, ∃ z₁ z₂ : SevastianovVertex 1 (boldFDj k d j),
      (sevastianovF 1 (boldFDj k d j)).Adj z₁ z₂ ∧
        boldFEmbJ k d j z₁ = a ∧ boldFEmbJ k d j z₂ = b)
    (by exact boldF_adj_iff_exists.symm)

private lemma boldF_adj_base_base {k d : ℕ} {w₁ w₂ : SevastianovVertex k (boldFD0 k d)} :
    (boldF k d).Adj (.base w₁) (.base w₂) ↔ (sevastianovF k (boldFD0 k d)).Adj w₁ w₂ := by
  rw [boldF_adj_iff_exists]
  constructor
  · rintro (⟨z₁, z₂, hadj, h₁, h₂⟩ | ⟨j, z₁, z₂, hadj, h₁, h₂⟩)
    · simp only [boldFEmb0_apply, BoldFVertex.base.injEq] at h₁ h₂
      rwa [← h₁, ← h₂]
    · have hne : z₁ ≠ z₂ := (sevastianovF 1 (boldFDj k d j)).ne_of_adj hadj
      rcases boldFEmbJ_eq_base_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases boldFEmbJ_eq_base_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact (adj_u_Ud j).symm
      · exact adj_u_Ud j
      · exact absurd rfl hne
  · exact fun hadj ↦ .inl ⟨w₁, w₂, hadj, rfl, rfl⟩

private lemma adj_of_branch_adj_embJ {k d : ℕ} {j : Fin k}
    {s : BoldFSubVertex (boldFDj k d j)} {z : SevastianovVertex 1 (boldFDj k d j)}
    (hadj : (boldF k d).Adj (.branch j s) (boldFEmbJ k d j z)) :
    (sevastianovF 1 (boldFDj k d j)).Adj (subToSev s) z := by
  rcases boldF_adj_iff_exists.mp hadj with ⟨_, _, _, h₁, _⟩ | ⟨j', y₁, y₂, hy, h₁, h₂⟩
  · simp at h₁
  · obtain ⟨hj, hy₁⟩ := boldFEmbJ_eq_branch_iff.mp h₁
    cases hj
    have hy₂ : y₂ = z := (boldFEmbJ k d j).injective h₂
    rwa [← hy₁, ← hy₂]

private lemma boldF_adj_embJ_iff {k d : ℕ} (j : Fin k)
    {z₁ z₂ : SevastianovVertex 1 (boldFDj k d j)} :
    (boldF k d).Adj (boldFEmbJ k d j z₁) (boldFEmbJ k d j z₂) ↔
      (sevastianovF 1 (boldFDj k d j)).Adj z₁ z₂ := by
  constructor
  · intro hadj
    have hne : z₁ ≠ z₂ := fun h ↦ (boldF k d).ne_of_adj hadj (congrArg _ h)
    rcases sev_one_cases z₁ with rfl | rfl | ⟨s₁, rfl⟩
    · rcases sev_one_cases z₂ with rfl | rfl | ⟨s₂, rfl⟩
      · exact absurd rfl hne
      · exact adj_u_Ud ⟨0, Nat.one_pos⟩
      · rw [boldFEmbJ_subToSev] at hadj
        exact (adj_of_branch_adj_embJ hadj.symm).symm
    · rcases sev_one_cases z₂ with rfl | rfl | ⟨s₂, rfl⟩
      · exact (adj_u_Ud ⟨0, Nat.one_pos⟩).symm
      · exact absurd rfl hne
      · rw [boldFEmbJ_subToSev] at hadj
        exact (adj_of_branch_adj_embJ hadj.symm).symm
    · rw [boldFEmbJ_subToSev] at hadj
      exact adj_of_branch_adj_embJ hadj
  · exact fun hadj ↦ boldF_adj_iff_exists.mpr (.inr ⟨j, z₁, z₂, hadj, rfl, rfl⟩)

/-- Induced subgraph embedding of the base gadget `F_0` into `boldF k d`. -/
def boldFGraphEmb0 (k d : ℕ) : sevastianovF k (boldFD0 k d) ↪g boldF k d where
  toEmbedding := boldFEmb0 k d
  map_rel_iff' := boldF_adj_base_base

/-- Evaluation of `boldFGraphEmb0` on a vertex `z`. -/
@[simp] theorem boldFGraphEmb0_apply (k d : ℕ) (z : SevastianovVertex k (boldFD0 k d)) :
    boldFGraphEmb0 k d z = .base z := by rfl

/-- Induced subgraph embedding of the `j`-th branch gadget `F_j` into `boldF k d`. -/
def boldFGraphEmbJ (k d : ℕ) (j : Fin k) :
    sevastianovF 1 (boldFDj k d j) ↪g boldF k d where
  toEmbedding := boldFEmbJ k d j
  map_rel_iff' := boldF_adj_embJ_iff j

/-- Evaluation of `boldFGraphEmbJ` coincides with `boldFEmbJ`. -/
@[simp] theorem boldFGraphEmbJ_apply (k d : ℕ) (j : Fin k)
    (z : SevastianovVertex 1 (boldFDj k d j)) :
    boldFGraphEmbJ k d j z = boldFEmbJ k d j z := by rfl

/-! ### 3. Structural Properties of `boldF k d` -/

/-- For every `k` and `d`, `boldF k d` is connected. -/
theorem connected_boldF (k d : ℕ) : (boldF k d).Connected := by
  have hu : ∀ v : BoldFVertex k d, (boldF k d).Reachable (.base .u) v := fun v ↦ by
    cases v with
    | base z =>
      exact ((connected_sevastianovF k (boldFD0 k d)) .u z).map (boldFGraphEmb0 k d).toHom
    | branch j s =>
      have hr := (connected_sevastianovF 1 (boldFDj k d j)) (.Ud ⟨0, Nat.one_pos⟩) (subToSev s)
      simpa [boldFEmbJ_subToSev] using hr.map (boldFGraphEmbJ k d j).toHom
  let _ : Nonempty (BoldFVertex k d) := ⟨.base .u⟩
  exact Connected.mk fun a b ↦ (hu a).symm.trans (hu b)

/-- For every `k` and `d`, `boldF k d` has at least one edge (`boldF k d ≠ ⊥`). -/
theorem boldF_ne_bot (k d : ℕ) : boldF k d ≠ ⊥ := fun h ↦ by
  have hadj : (boldF k d).Adj (.base .x) (.base .u) :=
    (boldFGraphEmb0 k d).map_adj_iff.mpr adj_x_u
  rw [h] at hadj; exact hadj

private def sevSide {b D : ℕ} : SevastianovVertex b D → Bool
  | .v | .v' | .vl | .vr | .x | .Ur _ | .Ud _ => false
  | .V0 _ | .Vl _ | .Vr _ | .wl | .wr | .u | .ur => true

private lemma sevSide_ne_of_adj {b D : ℕ} {a c : SevastianovVertex b D}
    (h : (sevastianovF b D).Adj a c) : sevSide a ≠ sevSide c := by
  cases a <;> cases c <;> simp [sevSide, sevastianovY_def] at h ⊢

private def boldFSide {k d : ℕ} : BoldFVertex k d → Bool
  | .base z => sevSide z
  | .branch _ s => !sevSide (subToSev s)

private lemma boldFSide_embJ {k d : ℕ} (j : Fin k) (z : SevastianovVertex 1 (boldFDj k d j)) :
    boldFSide (boldFEmbJ k d j z) = !sevSide z := by
  rcases sev_one_cases z with rfl | rfl | ⟨s, rfl⟩
  · rfl
  · rfl
  · rw [boldFEmbJ_subToSev]; rfl

/-- For every `k` and `d`, `boldF k d` is bipartite. -/
theorem isBipartite_boldF (k d : ℕ) : (boldF k d).IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {v | boldFSide v = false})
    (t := {v | boldFSide v = true}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h₁ h₂
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    rw [h₁] at h₂; cases h₂
  · intro a b hadj
    suffices hne : boldFSide a ≠ boldFSide b by
      simp only [Set.mem_ofPred_eq]
      cases ha : boldFSide a <;> cases hb : boldFSide b
      · exact absurd (ha.trans hb.symm) hne
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd (ha.trans hb.symm) hne
    rcases boldF_adj_iff_exists.mp hadj with ⟨z₁, z₂, hz, rfl, rfl⟩ | ⟨j, z₁, z₂, hz, rfl, rfl⟩
    · exact sevSide_ne_of_adj hz
    · rw [boldFSide_embJ, boldFSide_embJ]
      exact fun heq ↦ sevSide_ne_of_adj hz (Bool.not_inj heq)

/-! ### 4. Restriction and Gluing API for `ℤ`-Interval Colorings -/

private lemma star_base_of_forall_ne_Ud {k d : ℕ} {z : SevastianovVertex k (boldFD0 k d)}
    (hz : ∀ j : Fin k, z ≠ .Ud j) {w : BoldFVertex k d} :
    (boldF k d).Adj (.base z) w ↔
      ∃ z' : SevastianovVertex k (boldFD0 k d),
        (sevastianovF k (boldFD0 k d)).Adj z z' ∧ w = .base z' := by
  constructor
  · intro hadj
    rcases boldF_adj_iff_exists.mp hadj with ⟨z₁, z₂, h0, h₁, rfl⟩ | ⟨j, z₁, z₂, hj, h₁, rfl⟩
    · simp only [boldFEmb0_apply, BoldFVertex.base.injEq] at h₁
      exact ⟨z₂, h₁ ▸ h0, rfl⟩
    · rcases boldFEmbJ_eq_base_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl (hz j)
      · obtain rfl := (sevastianovF_adj_Ud ⟨0, Nat.one_pos⟩).mp hj
        exact ⟨.Ud j, adj_u_Ud j, rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact boldF_adj_base_base.mpr hz'

private lemma star_embJ_of_ne_Ud {k d : ℕ} (j : Fin k)
    {z : SevastianovVertex 1 (boldFDj k d j)} (hz : z ≠ .Ud ⟨0, Nat.one_pos⟩)
    {w : BoldFVertex k d} :
    (boldF k d).Adj (boldFEmbJ k d j z) w ↔
      ∃ z' : SevastianovVertex 1 (boldFDj k d j),
        (sevastianovF 1 (boldFDj k d j)).Adj z z' ∧ w = boldFEmbJ k d j z' := by
  constructor
  · intro hadj
    rcases sev_one_cases z with rfl | rfl | ⟨s, rfl⟩
    · rcases boldF_adj_iff_exists.mp hadj with ⟨z₁, z₂, h0, h₁, rfl⟩ | ⟨j', z₁, z₂, hj, h₁, rfl⟩
      · simp only [boldFEmbJ_u, boldFEmb0_apply, BoldFVertex.base.injEq] at h₁
        subst h₁
        obtain rfl := (sevastianovF_adj_Ud j).mp h0
        exact ⟨.Ud ⟨0, Nat.one_pos⟩, adj_u_Ud ⟨0, Nat.one_pos⟩, rfl⟩
      · simp only [boldFEmbJ_u] at h₁
        rcases boldFEmbJ_eq_base_iff.mp h₁ with ⟨rfl, hUd⟩ | ⟨rfl, hu⟩
        · obtain rfl := (SevastianovVertex.Ud.inj hUd).symm
          exact ⟨z₂, hj, rfl⟩
        · cases hu
    · exact absurd rfl hz
    · rw [boldFEmbJ_subToSev] at hadj
      rcases boldF_adj_iff_exists.mp hadj with ⟨_, _, _, h₁, _⟩ | ⟨j', y₁, z₂, hj, h₁, rfl⟩
      · simp at h₁
      · obtain ⟨hj_eq, hy₁⟩ := boldFEmbJ_eq_branch_iff.mp h₁
        cases hj_eq
        exact ⟨z₂, hy₁ ▸ hj, rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact (boldF_adj_embJ_iff j).mpr hz'

private lemma vertex_star_dichotomy {k d : ℕ} (v : BoldFVertex k d) :
    (∃ z : SevastianovVertex k (boldFD0 k d), (∀ j : Fin k, z ≠ .Ud j) ∧ v = .base z) ∨
      ∃ (j : Fin k) (z : SevastianovVertex 1 (boldFDj k d j)),
        z ≠ .Ud ⟨0, Nat.one_pos⟩ ∧ v = boldFEmbJ k d j z := by
  cases v with
  | base z =>
    by_cases h : ∃ j : Fin k, z = .Ud j
    · obtain ⟨j, rfl⟩ := h
      exact .inr ⟨j, .u, by simp, rfl⟩
    · push Not at h
      exact .inl ⟨z, h, rfl⟩
  | branch j s =>
    exact .inr ⟨j, subToSev s, subToSev_ne_Ud s _, (boldFEmbJ_subToSev k d j s).symm⟩

private lemma incidentColorSet_pullback_boldF0_eq {k d : ℕ} (C : (boldF k d).EdgeLabeling ℤ)
    {z : SevastianovVertex k (boldFD0 k d)} (hz : ∀ j : Fin k, z ≠ .Ud j) :
    (C.pullback (boldFGraphEmb0 k d).toHom).incidentColorSet z =
      C.incidentColorSet (.base z) := by
  refine Set.Subset.antisymm
    (C.incidentColorSet_pullback_hom_subset (boldFGraphEmb0 k d).toHom z) fun c hc ↦ ?_
  obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
  obtain ⟨z', hz', rfl⟩ := (star_base_of_forall_ne_Ud hz).mp hw
  exact EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨z', hz', rfl⟩

private lemma incidentColorSet_pullback_boldFJ_eq {k d : ℕ} (j : Fin k)
    (C : (boldF k d).EdgeLabeling ℤ) {z : SevastianovVertex 1 (boldFDj k d j)}
    (hz : z ≠ .Ud ⟨0, Nat.one_pos⟩) :
    (C.pullback (boldFGraphEmbJ k d j).toHom).incidentColorSet z =
      C.incidentColorSet (boldFEmbJ k d j z) := by
  refine Set.Subset.antisymm
    (C.incidentColorSet_pullback_hom_subset (boldFGraphEmbJ k d j).toHom z) fun c hc ↦ ?_
  obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
  obtain ⟨z', hz', rfl⟩ := (star_embJ_of_ne_Ud j hz).mp hw
  exact EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨z', hz', rfl⟩

private lemma ordConnected_incidentColorSet_Ud {b D : ℕ}
    (C : (sevastianovF b D).EdgeLabeling ℤ) (j : Fin b) :
    Set.OrdConnected (C.incidentColorSet (.Ud j)) := by
  have hsing : C.incidentColorSet (.Ud j) = {C.get (.Ud j) .u (adj_u_Ud j).symm} := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hw, hc⟩ ↦ hc ▸ by obtain rfl := (sevastianovF_adj_Ud j).mp hw; rfl,
      fun hc ↦ ⟨.u, (adj_u_Ud j).symm, hc.symm⟩⟩
  rw [hsing]; exact Set.ordConnected_singleton

/-- Restricting any `ℤ`-interval coloring of `boldF k d` to the base gadget `F_0` yields a
`ℤ`-interval coloring of `F_0`. -/
theorem isIntIntervalEdgeColoring_pullback_boldF0 {k d : ℕ}
    {C : (boldF k d).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (boldF k d) C) :
    IsIntIntervalEdgeColoring (sevastianovF k (boldFD0 k d))
      (C.pullback (boldFGraphEmb0 k d).toHom) := by
  refine ⟨hC.isProperEdgeColoring.pullback_of_injective (boldFGraphEmb0 k d).toHom
    (boldFGraphEmb0 k d).injective, fun z ↦ ?_⟩
  by_cases h : ∃ j : Fin k, z = .Ud j
  · obtain ⟨j, rfl⟩ := h; exact ordConnected_incidentColorSet_Ud _ j
  · push Not at h
    rw [incidentColorSet_pullback_boldF0_eq C h]
    exact hC.ordConnected_incidentColorSet (.base z)

/-- Restricting any `ℤ`-interval coloring of `boldF k d` to the `j`-th branch gadget `F_j` yields
a `ℤ`-interval coloring of `F_j`. -/
theorem isIntIntervalEdgeColoring_pullback_boldFJ {k d : ℕ} (j : Fin k)
    {C : (boldF k d).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (boldF k d) C) :
    IsIntIntervalEdgeColoring (sevastianovF 1 (boldFDj k d j))
      (C.pullback (boldFGraphEmbJ k d j).toHom) := by
  refine ⟨hC.isProperEdgeColoring.pullback_of_injective (boldFGraphEmbJ k d j).toHom
    (boldFGraphEmbJ k d j).injective, fun z ↦ ?_⟩
  by_cases hz : z = .Ud ⟨0, Nat.one_pos⟩
  · subst hz; exact ordConnected_incidentColorSet_Ud _ ⟨0, Nat.one_pos⟩
  · rw [incidentColorSet_pullback_boldFJ_eq j C hz]
    exact hC.ordConnected_incidentColorSet (boldFEmbJ k d j z)

private lemma mapEdgeSet_boldFJ_pendant_eq {k d : ℕ} (j : Fin k) :
    (boldFGraphEmbJ k d j).toHom.mapEdgeSet (pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩) =
      (boldFGraphEmb0 k d).toHom.mapEdgeSet (pendantEdge k (boldFD0 k d) j) := by
  ext1
  rw [Hom.mapEdgeSet_coe, Hom.mapEdgeSet_coe, coe_pendantEdge, coe_pendantEdge]
  exact Sym2.eq_swap

/-- For any edge labeling `C` of `boldF k d`, the color pulled back to the unique pendant edge of
`F_j` equals the color pulled back to the `j`-th pendant edge of `F_0`. -/
theorem pullback_boldFJ_pendant_eq {k d : ℕ} (j : Fin k)
    (C : (boldF k d).EdgeLabeling ℤ) :
    C.pullback (boldFGraphEmbJ k d j).toHom (pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩) =
      C.pullback (boldFGraphEmb0 k d).toHom (pendantEdge k (boldFD0 k d) j) := by
  rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply, mapEdgeSet_boldFJ_pendant_eq]

private lemma edge_mem_base_or_branch {k d : ℕ} (e : (boldF k d).edgeSet) :
    (∃ e0 : (sevastianovF k (boldFD0 k d)).edgeSet,
      (boldFGraphEmb0 k d).toHom.mapEdgeSet e0 = e) ∨
    ∃ (j : Fin k) (ej : (sevastianovF 1 (boldFDj k d j)).edgeSet),
      (boldFGraphEmbJ k d j).toHom.mapEdgeSet ej = e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with | _ a b =>
  rcases boldF_adj_iff_exists.mp hs with ⟨z₁, z₂, h0, rfl, rfl⟩ | ⟨j, z₁, z₂, hj, rfl, rfl⟩
  · exact .inl ⟨⟨s(z₁, z₂), h0⟩, Subtype.ext (by simp [Hom.mapEdgeSet_coe])⟩
  · exact .inr ⟨j, ⟨s(z₁, z₂), hj⟩, Subtype.ext (by simp [Hom.mapEdgeSet_coe])⟩

/-- The global palette `Set.range C` on `boldF k d` is the union of the palette on `F_0` and the
palettes on all `F_j` (`j : Fin k`). -/
theorem range_boldF_eq_union {k d : ℕ} (C : (boldF k d).EdgeLabeling ℤ) :
    Set.range C =
      Set.range (C.pullback (boldFGraphEmb0 k d).toHom) ∪
        ⋃ j : Fin k, Set.range (C.pullback (boldFGraphEmbJ k d j).toHom) := by
  ext c
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨e, rfl⟩
    rcases edge_mem_base_or_branch e with ⟨e0, rfl⟩ | ⟨j, ej, rfl⟩
    · exact .inl ⟨e0, rfl⟩
    · exact .inr ⟨j, ej, rfl⟩
  · rintro (⟨e0, rfl⟩ | ⟨j, ej, rfl⟩)
    · exact ⟨(boldFGraphEmb0 k d).toHom.mapEdgeSet e0, rfl⟩
    · exact ⟨(boldFGraphEmbJ k d j).toHom.mapEdgeSet ej, rfl⟩

private lemma eq_pendantEdge_of_forall_mem {D : ℕ} {ej : (sevastianovF 1 D).edgeSet}
    (hmem : ∀ z ∈ (ej : Sym2 (SevastianovVertex 1 D)),
      z = .u ∨ z = .Ud ⟨0, Nat.one_pos⟩) :
    ej = pendantEdge 1 D ⟨0, Nat.one_pos⟩ := by
  obtain ⟨sj, hsj⟩ := ej
  induction sj using Sym2.ind with | _ z₁ z₂ =>
  have hne : z₁ ≠ z₂ := (sevastianovF 1 D).ne_of_adj hsj
  have hz₁ := hmem z₁ (Sym2.mem_mk_left z₁ z₂)
  have hz₂ := hmem z₂ (Sym2.mem_mk_right z₁ z₂)
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
  · exact absurd rfl hne
  · ext1; simp [coe_pendantEdge]
  · ext1; simp [coe_pendantEdge, Sym2.eq_swap]
  · exact absurd rfl hne

private lemma overlap_edge_eq_pendants {k d : ℕ} {j : Fin k}
    {e0 : (sevastianovF k (boldFD0 k d)).edgeSet}
    {ej : (sevastianovF 1 (boldFDj k d j)).edgeSet}
    (heq : (boldFGraphEmb0 k d).toHom.mapEdgeSet e0 =
      (boldFGraphEmbJ k d j).toHom.mapEdgeSet ej) :
    e0 = pendantEdge k (boldFD0 k d) j ∧
      ej = pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩ := by
  have hej : ej = pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩ := by
    refine eq_pendantEdge_of_forall_mem fun z hz ↦ ?_
    obtain ⟨s0, _⟩ := e0
    induction s0 using Sym2.ind with | _ w₁ w₂ =>
    have hmap : boldFEmbJ k d j z ∈ (s(.base w₁, .base w₂) : Sym2 (BoldFVertex k d)) := by
      have hs : (s(BoldFVertex.base w₁, BoldFVertex.base w₂) : Sym2 (BoldFVertex k d)) =
          Sym2.map (boldFEmbJ k d j) ej.1 := by
        simpa [Hom.mapEdgeSet_coe] using congrArg Subtype.val heq
      rw [hs]; exact Sym2.mem_map.mpr ⟨z, hz, rfl⟩
    rcases Sym2.mem_iff.mp hmap with h | h <;>
      (rcases boldFEmbJ_eq_base_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
       · exact .inl rfl
       · exact .inr rfl)
  refine ⟨(boldFGraphEmb0 k d).mapEdgeSet.injective ?_, hej⟩
  change (boldFGraphEmb0 k d).toHom.mapEdgeSet e0 =
    (boldFGraphEmb0 k d).toHom.mapEdgeSet (pendantEdge k (boldFD0 k d) j)
  rw [heq, hej, mapEdgeSet_boldFJ_pendant_eq]

private lemma branch_edge_unique {k d : ℕ} {j j' : Fin k}
    {ej : (sevastianovF 1 (boldFDj k d j)).edgeSet}
    {ej' : (sevastianovF 1 (boldFDj k d j')).edgeSet}
    (hnot0 : ¬ ∃ e0 : (sevastianovF k (boldFD0 k d)).edgeSet,
      (boldFGraphEmb0 k d).toHom.mapEdgeSet e0 =
        (boldFGraphEmbJ k d j).toHom.mapEdgeSet ej)
    (heq : (boldFGraphEmbJ k d j').toHom.mapEdgeSet ej' =
      (boldFGraphEmbJ k d j).toHom.mapEdgeSet ej) :
    j' = j ∧ HEq ej' ej := by
  have hj_eq : j' = j := by
    by_cases hex : ∃ z ∈ ej.1, ∃ s, z = subToSev s
    · obtain ⟨_, hz, s, rfl⟩ := hex
      have hmem : BoldFVertex.branch j s ∈ Sym2.map (boldFEmbJ k d j') ej'.1 := by
        have hs : Sym2.map (boldFEmbJ k d j') ej'.1 = Sym2.map (boldFEmbJ k d j) ej.1 := by
          simpa [Hom.mapEdgeSet_coe] using congrArg Subtype.val heq
        rw [hs, ← boldFEmbJ_subToSev]; exact Sym2.mem_map.mpr ⟨subToSev s, hz, rfl⟩
      obtain ⟨_, _, hy⟩ := Sym2.mem_map.mp hmem
      exact (boldFEmbJ_eq_branch_iff.mp hy).1
    · push Not at hex
      have hej := eq_pendantEdge_of_forall_mem (ej := ej) fun z hz ↦
        (sev_one_cases z).imp id fun h ↦ h.resolve_right fun ⟨s, hs⟩ ↦ hex z hz s hs
      exact absurd ⟨pendantEdge k (boldFD0 k d) j,
        hej ▸ (mapEdgeSet_boldFJ_pendant_eq j).symm⟩ hnot0
  subst hj_eq
  exact ⟨rfl, heq_of_eq ((boldFGraphEmbJ k d j').mapEdgeSet.injective heq)⟩

private lemma choose_branch_apply {k d : ℕ}
    (Cj : ∀ j : Fin k, (sevastianovF 1 (boldFDj k d j)).EdgeLabeling ℤ)
    {j j' : Fin k} {ej : (sevastianovF 1 (boldFDj k d j)).edgeSet}
    {ej' : (sevastianovF 1 (boldFDj k d j')).edgeSet}
    (h : j' = j ∧ HEq ej' ej) : Cj j' ej' = Cj j ej := by
  rcases h with ⟨rfl, he⟩; cases eq_of_heq he; rfl

/-- Gluing theorem for `boldF k d`: any `ℤ`-interval coloring `C0` of `F_0` and family of
`ℤ`-interval colorings `Cj j` of `F_j` (`j : Fin k`) agreeing on the identified pendant edges
glue to a `ℤ`-interval coloring `C` of `boldF k d` with `Set.range C = Set.range C0 ∪ ⋃ j,
Set.range (Cj j)`. -/
theorem exists_glued_boldF_coloring {k d : ℕ}
    (C0 : (sevastianovF k (boldFD0 k d)).EdgeLabeling ℤ)
    (Cj : ∀ j : Fin k, (sevastianovF 1 (boldFDj k d j)).EdgeLabeling ℤ)
    (hC0 : IsIntIntervalEdgeColoring (sevastianovF k (boldFD0 k d)) C0)
    (hCj : ∀ j : Fin k, IsIntIntervalEdgeColoring (sevastianovF 1 (boldFDj k d j)) (Cj j))
    (hcompat : ∀ j : Fin k,
      Cj j (pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩) =
        C0 (pendantEdge k (boldFD0 k d) j)) :
    ∃ C : (boldF k d).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (boldF k d) C ∧
      Set.range C = Set.range C0 ∪ ⋃ j : Fin k, Set.range (Cj j) := by
  classical
  let C : (boldF k d).EdgeLabeling ℤ := fun e ↦
    if h0 : ∃ e0 : (sevastianovF k (boldFD0 k d)).edgeSet,
        (boldFGraphEmb0 k d).toHom.mapEdgeSet e0 = e then
      C0 h0.choose
    else
      let hj := (edge_mem_base_or_branch e).resolve_left h0
      Cj hj.choose hj.choose_spec.choose
  have hp0 : C.pullback (boldFGraphEmb0 k d).toHom = C0 := by
    funext e0; rw [EdgeLabeling.pullback_apply]; dsimp only [C]; split_ifs with h0
    · exact congrArg C0 ((boldFGraphEmb0 k d).mapEdgeSet.injective h0.choose_spec)
    · exact absurd ⟨e0, rfl⟩ h0
  have hpj : ∀ j : Fin k, C.pullback (boldFGraphEmbJ k d j).toHom = Cj j := fun j ↦ by
    funext ej; rw [EdgeLabeling.pullback_apply]; dsimp only [C]; split_ifs with h0
    · obtain ⟨he0, hej⟩ := overlap_edge_eq_pendants h0.choose_spec
      rw [he0, hej, hcompat j]
    · have hspec := ((edge_mem_base_or_branch _).resolve_left h0).choose_spec.choose_spec
      exact choose_branch_apply Cj (branch_edge_unique h0 hspec)
  refine ⟨C, ⟨isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ h₂ hcol ↦ ?_, fun v ↦ ?_⟩, ?_⟩
  · rcases vertex_star_dichotomy v with ⟨z, hz, rfl⟩ | ⟨j, z, hz, rfl⟩
    · obtain ⟨z₁, hz₁, rfl⟩ := (star_base_of_forall_ne_Ud hz).mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := (star_base_of_forall_ne_Ud hz).mp h₂
      have hc : C0 ⟨s(z, z₁), hz₁⟩ = C0 ⟨s(z, z₂), hz₂⟩ := by
        rw [← hp0, EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]; exact hcol
      exact congrArg BoldFVertex.base
        (isProperEdgeColoring_iff_forall_adj.mp hC0.isProperEdgeColoring z z₁ z₂ hz₁ hz₂ hc)
    · obtain ⟨z₁, hz₁, rfl⟩ := (star_embJ_of_ne_Ud j hz).mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := (star_embJ_of_ne_Ud j hz).mp h₂
      have hc : Cj j ⟨s(z, z₁), hz₁⟩ = Cj j ⟨s(z, z₂), hz₂⟩ := by
        rw [← hpj j, EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]; exact hcol
      exact congrArg (boldFEmbJ k d j)
        (isProperEdgeColoring_iff_forall_adj.mp (hCj j).isProperEdgeColoring z z₁ z₂ hz₁ hz₂ hc)
  · rcases vertex_star_dichotomy v with ⟨z, hz, rfl⟩ | ⟨j, z, hz, rfl⟩
    · rw [← incidentColorSet_pullback_boldF0_eq C hz, hp0]
      exact hC0.ordConnected_incidentColorSet z
    · rw [← incidentColorSet_pullback_boldFJ_eq j C hz, hpj j]
      exact (hCj j).ordConnected_incidentColorSet z
  · simp only [range_boldF_eq_union C, hp0, hpj]

end Papers.arxiv_2205_05947
