module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Tactic.Ring

/-!
# Edge-Weighted Tree Attachment and Rooted Binary Tree Join

This module develops edge-weighted tree attachment distances and degree/leaf characterizations on
`SimpleGraph.attachTree` and the binary root join `joinBinaryRoot` for the proof of Lemma 1
(, `13664-ARX.tex:223-231`) of `arXiv:2202.13844v4`.

## Main declarations

- `Papers.arxiv_2202_13844.attachWeight`,
  `Papers.arxiv_2202_13844.treeDist_attachTree_inl_inl`,
  `Papers.arxiv_2202_13844.treeDist_attachTree_inr_inr`,
  `Papers.arxiv_2202_13844.treeDist_attachTree_inl_inr`,
  `Papers.arxiv_2202_13844.treeDist_attachTree_inr_inl`
- `Papers.arxiv_2202_13844.joinBinaryRoot`,
  `Papers.arxiv_2202_13844.joinBinaryWeight`,
  `Papers.arxiv_2202_13844.isTree_joinBinaryRoot`
- `Papers.arxiv_2202_13844.IsBinaryBranch`,
  `Papers.arxiv_2202_13844.isBinaryBranch_bot_unit`,
  `Papers.arxiv_2202_13844.isFullBinaryTreeWithRoot_joinBinaryRoot`,
  `Papers.arxiv_2202_13844.isBinaryBranch_joinBinaryRoot`,
  `Papers.arxiv_2202_13844.joinBinaryLeafEquiv`
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

/-! ### 1. Weighted Tree Attachment (`SimpleGraph.attachTree`) -/

section AttachWeight

/-- Edge-weight function on `attachTree T₁ T₂ a b` extending `w₁` on `T₁` and `w₂` on `T₂` with
bridge weight `w_ab` across `Sum.inl _ ↔ Sum.inr _`. -/
def attachWeight {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ)
    (w_ab : ℝ) : Sym2 (I₁ ⊕ I₂) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl u, .inl v => w₁ s(u, v)
    | .inr u, .inr v => w₂ s(u, v)
    | .inl _, .inr _ => w_ab
    | .inr _, .inl _ => w_ab,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

lemma attachWeight_def {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) :
    attachWeight w₁ w₂ w_ab =
      Sym2.lift ⟨fun x y ↦ match x, y with
        | .inl u, .inl v => w₁ s(u, v)
        | .inr u, .inr v => w₂ s(u, v)
        | .inl _, .inr _ => w_ab
        | .inr _, .inl _ => w_ab,
        fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩ := by rfl

@[simp]
lemma attachWeight_inl_inl {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ)
    (w_ab : ℝ) (u v : I₁) :
    attachWeight w₁ w₂ w_ab s(.inl u, .inl v) = w₁ s(u, v) := by rfl

@[simp]
lemma attachWeight_inr_inr {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ)
    (w_ab : ℝ) (u v : I₂) :
    attachWeight w₁ w₂ w_ab s(.inr u, .inr v) = w₂ s(u, v) := by rfl

@[simp]
lemma attachWeight_inl_inr {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ)
    (w_ab : ℝ) (u : I₁) (v : I₂) :
    attachWeight w₁ w₂ w_ab s(.inl u, .inr v) = w_ab := by rfl

@[simp]
lemma attachWeight_inr_inl {I₁ I₂ : Type*} (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ)
    (w_ab : ℝ) (u : I₂) (v : I₁) :
    attachWeight w₁ w₂ w_ab s(.inr u, .inl v) = w_ab := by rfl

/-- `attachWeight w₁ w₂ w_ab` is non-negative when `w₁`, `w₂`, and `w_ab` are non-negative. -/
lemma attachWeight_nonneg {I₁ I₂ : Type*} {w₁ : Sym2 I₁ → ℝ} {w₂ : Sym2 I₂ → ℝ}
    {w_ab : ℝ} (hw₁ : ∀ e, 0 ≤ w₁ e) (hw₂ : ∀ e, 0 ≤ w₂ e) (hab : 0 ≤ w_ab) :
    ∀ e : Sym2 (I₁ ⊕ I₂), 0 ≤ attachWeight w₁ w₂ w_ab e := by
  refine Sym2.ind fun x y ↦ ?_
  cases x <;> cases y <;> simp [hw₁, hw₂, hab]

private lemma walkWeight_map_attachTreeInlHom {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {a : I₁} {b : I₂}
    (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) {u v : I₁} (p : T₁.Walk u v) :
    walkWeight (attachWeight w₁ w₂ w_ab) (p.map (attachTreeInlHom T₁ T₂ a b)) =
      walkWeight w₁ p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]
    rfl

private lemma walkWeight_map_attachTreeInrHom {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {a : I₁} {b : I₂}
    (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) {u v : I₂} (p : T₂.Walk u v) :
    walkWeight (attachWeight w₁ w₂ w_ab) (p.map (attachTreeInrHom T₁ T₂ a b)) =
      walkWeight w₂ p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]
    rfl

private lemma attachTreeInlHom_injective {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    Function.Injective (attachTreeInlHom T₁ T₂ a b) := by
  intro x y h
  simpa [attachTreeInlHom_apply] using h

private lemma attachTreeInrHom_injective {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    Function.Injective (attachTreeInrHom T₁ T₂ a b) := by
  intro x y h
  simpa [attachTreeInrHom_apply] using h

private lemma mem_support_map_attachTreeInlHom {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {a : I₁} {b : I₂}
    {u v : I₁} (p : T₁.Walk u v) {z : I₁ ⊕ I₂}
    (hz : z ∈ (p.map (attachTreeInlHom T₁ T₂ a b)).support) :
    ∃ x : I₁, z = .inl x := by
  induction p with
  | nil =>
    rw [Walk.map_nil, Walk.support_nil, List.mem_singleton, attachTreeInlHom_apply] at hz
    exact ⟨_, hz⟩
  | cons _ p ih =>
    rw [Walk.map_cons, Walk.support_cons, List.mem_cons, attachTreeInlHom_apply] at hz
    rcases hz with rfl | hz
    · exact ⟨_, rfl⟩
    · exact ih hz

private lemma mem_support_map_attachTreeInrHom {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {a : I₁} {b : I₂}
    {u v : I₂} (p : T₂.Walk u v) {z : I₁ ⊕ I₂}
    (hz : z ∈ (p.map (attachTreeInrHom T₁ T₂ a b)).support) :
    ∃ y : I₂, z = .inr y := by
  induction p with
  | nil =>
    rw [Walk.map_nil, Walk.support_nil, List.mem_singleton, attachTreeInrHom_apply] at hz
    exact ⟨_, hz⟩
  | cons _ p ih =>
    rw [Walk.map_cons, Walk.support_cons, List.mem_cons, attachTreeInrHom_apply] at hz
    rcases hz with rfl | hz
    · exact ⟨_, rfl⟩
    · exact ih hz

/-- Tree distance between left-summand vertices in `attachTree T₁ T₂ a b`. -/
theorem treeDist_attachTree_inl_inl {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (a : I₁) (b : I₂) (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) (u v : I₁) :
    treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab) (.inl u) (.inl v) =
      treeDist h₁ w₁ u v := by
  have hp : ((h₁.uniquePath u v).map (attachTreeInlHom T₁ T₂ a b)).IsPath :=
    (h₁.uniquePath_isPath u v).map (attachTreeInlHom_injective T₁ T₂ a b)
  change treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab)
    (attachTreeInlHom T₁ T₂ a b u) (attachTreeInlHom T₁ T₂ a b v) = treeDist h₁ w₁ u v
  rw [treeDist_eq_walkWeight_of_isPath _ _ hp, walkWeight_map_attachTreeInlHom, ← treeDist_def]

/-- Tree distance between right-summand vertices in `attachTree T₁ T₂ a b`. -/
theorem treeDist_attachTree_inr_inr {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (a : I₁) (b : I₂) (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) (u v : I₂) :
    treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab) (.inr u) (.inr v) =
      treeDist h₂ w₂ u v := by
  have hp : ((h₂.uniquePath u v).map (attachTreeInrHom T₁ T₂ a b)).IsPath :=
    (h₂.uniquePath_isPath u v).map (attachTreeInrHom_injective T₁ T₂ a b)
  change treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab)
    (attachTreeInrHom T₁ T₂ a b u) (attachTreeInrHom T₁ T₂ a b v) = treeDist h₂ w₂ u v
  rw [treeDist_eq_walkWeight_of_isPath _ _ hp, walkWeight_map_attachTreeInrHom, ← treeDist_def]

/-- Tree distance from a left-summand vertex to a right-summand vertex in
`attachTree T₁ T₂ a b`. -/
theorem treeDist_attachTree_inl_inr {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (a : I₁) (b : I₂) (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) (u : I₁) (v : I₂) :
    treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab) (.inl u) (.inr v) =
      treeDist h₁ w₁ u a + w_ab + treeDist h₂ w₂ b v := by
  let p₁ := (h₁.uniquePath u a).map (attachTreeInlHom T₁ T₂ a b)
  let p₂ := (h₂.uniquePath b v).map (attachTreeInrHom T₁ T₂ a b)
  have hadj : (attachTree T₁ T₂ a b).Adj
      (attachTreeInlHom T₁ T₂ a b a) (attachTreeInrHom T₁ T₂ a b b) := by
    change (attachTree T₁ T₂ a b).Adj (.inl a) (.inr b)
    simp
  have hp₁ : p₁.IsPath :=
    (h₁.uniquePath_isPath u a).map (attachTreeInlHom_injective T₁ T₂ a b)
  have hp₂ : p₂.IsPath :=
    (h₂.uniquePath_isPath b v).map (attachTreeInrHom_injective T₁ T₂ a b)
  have hp : (p₁.append (.cons hadj p₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.nodup_append]
    refine ⟨hp₁.support_nodup, hp₂.support_nodup, ?_⟩
    intro x hx₁ y hx₂ hxy
    subst hxy
    rcases mem_support_map_attachTreeInlHom (h₁.uniquePath u a) hx₁ with ⟨x₁, h1⟩
    rcases mem_support_map_attachTreeInrHom (h₂.uniquePath b v) hx₂ with ⟨x₂, h2⟩
    exact Sum.inl_ne_inr (h1.symm.trans h2)
  change treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab)
    (attachTreeInlHom T₁ T₂ a b u) (attachTreeInrHom T₁ T₂ a b v) =
    treeDist h₁ w₁ u a + w_ab + treeDist h₂ w₂ b v
  rw [treeDist_eq_walkWeight_of_isPath _ _ hp, walkWeight_append, walkWeight_cons]
  have hw₁ : walkWeight (attachWeight w₁ w₂ w_ab) p₁ = treeDist h₁ w₁ u a := by
    rw [walkWeight_map_attachTreeInlHom, ← treeDist_def]
  have hw₂ : walkWeight (attachWeight w₁ w₂ w_ab) p₂ = treeDist h₂ w₂ b v := by
    rw [walkWeight_map_attachTreeInrHom, ← treeDist_def]
  have hw_ab : attachWeight w₁ w₂ w_ab
      s(attachTreeInlHom T₁ T₂ a b a, attachTreeInrHom T₁ T₂ a b b) = w_ab := rfl
  rw [hw₁, hw₂, hw_ab]
  ring

/-- Tree distance from a right-summand vertex to a left-summand vertex in
`attachTree T₁ T₂ a b`. -/
theorem treeDist_attachTree_inr_inl {I₁ I₂ : Type*}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (a : I₁) (b : I₂) (w₁ : Sym2 I₁ → ℝ) (w₂ : Sym2 I₂ → ℝ) (w_ab : ℝ) (v : I₂) (u : I₁) :
    treeDist (isTree_attachTree h₁ h₂ a b) (attachWeight w₁ w₂ w_ab) (.inr v) (.inl u) =
      treeDist h₂ w₂ v b + w_ab + treeDist h₁ w₁ a u := by
  rw [treeDist_comm (isTree_attachTree h₁ h₂ a b), treeDist_attachTree_inl_inr h₁ h₂,
    treeDist_comm h₁, treeDist_comm h₂]
  ring

private lemma neighborSet_attachTree_inl_of_ne {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) {u : I₁} (hu : u ≠ a) :
    (attachTree T₁ T₂ a b).neighborSet (.inl u) = Sum.inl '' (T₁.neighborSet u) := by
  ext z
  cases z with
  | inl x => simp
  | inr y => simp [hu]

private lemma neighborSet_attachTree_inl_self {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    (attachTree T₁ T₂ a b).neighborSet (.inl a) =
      insert (.inr b) (Sum.inl '' (T₁.neighborSet a)) := by
  ext z
  cases z with
  | inl x => simp
  | inr y => simp [eq_comm]

private lemma neighborSet_attachTree_inr_of_ne {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) {v : I₂} (hv : v ≠ b) :
    (attachTree T₁ T₂ a b).neighborSet (.inr v) = Sum.inr '' (T₂.neighborSet v) := by
  ext z
  cases z with
  | inl x => simp [hv]
  | inr y => simp

private lemma neighborSet_attachTree_inr_self {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    (attachTree T₁ T₂ a b).neighborSet (.inr b) =
      insert (.inl a) (Sum.inr '' (T₂.neighborSet b)) := by
  ext z
  cases z with
  | inl x => simp [eq_comm]
  | inr y => simp

private lemma ncard_neighborSet_attachTree_inl_of_ne {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) {u : I₁} (hu : u ≠ a) :
    ((attachTree T₁ T₂ a b).neighborSet (.inl u)).ncard = (T₁.neighborSet u).ncard := by
  rw [neighborSet_attachTree_inl_of_ne T₁ T₂ a b hu,
    Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_attachTree_inl_self {I₁ I₂ : Type*} [Finite I₁]
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    ((attachTree T₁ T₂ a b).neighborSet (.inl a)).ncard = (T₁.neighborSet a).ncard + 1 := by
  rw [neighborSet_attachTree_inl_self, Set.ncard_insert_of_notMem,
    Set.ncard_image_of_injective _ Sum.inl_injective]
  rintro ⟨x, _, h⟩
  exact Sum.inl_ne_inr h

private lemma ncard_neighborSet_attachTree_inr_of_ne {I₁ I₂ : Type*}
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) {v : I₂} (hv : v ≠ b) :
    ((attachTree T₁ T₂ a b).neighborSet (.inr v)).ncard = (T₂.neighborSet v).ncard := by
  rw [neighborSet_attachTree_inr_of_ne T₁ T₂ a b hv,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma ncard_neighborSet_attachTree_inr_self {I₁ I₂ : Type*} [Finite I₂]
    (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    ((attachTree T₁ T₂ a b).neighborSet (.inr b)).ncard = (T₂.neighborSet b).ncard + 1 := by
  rw [neighborSet_attachTree_inr_self, Set.ncard_insert_of_notMem,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rintro ⟨y, _, h⟩
  exact Sum.inr_ne_inl h

end AttachWeight

/-! ### 2. Binary Root Join of Two Rooted Trees (`joinBinaryRoot`) -/

section JoinBinaryRoot

/-- The single-vertex graph `(⊥ : SimpleGraph Unit)` is a tree. -/
theorem isTree_bot_unit : (⊥ : SimpleGraph Unit).IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun u p hp ↦ ?_⟩
  · cases u; cases v; exact Reachable.refl ()
  · cases p with
    | nil => exact hp.ne_nil rfl
    | cons h _ => exact h.elim

/-- Binary tree join of two rooted trees `(T₁, r₁)` and `(T₂, r₂)` under a fresh degree-2 root
`Sum.inl (Sum.inl ())` via `SimpleGraph.attachTree`. -/
def joinBinaryRoot {W₁ W₂ : Type*} (T₁ : SimpleGraph W₁) (T₂ : SimpleGraph W₂)
    (r₁ : W₁) (r₂ : W₂) : SimpleGraph ((Unit ⊕ W₁) ⊕ W₂) :=
  attachTree (attachTree (⊥ : SimpleGraph Unit) T₁ () r₁) T₂ (.inl ()) r₂

/-- Edge-weight function on `joinBinaryRoot T₁ T₂ r₁ r₂` assigning edge weights `wl` to the left
root edge and `wr` to the right root edge. -/
def joinBinaryWeight {W₁ W₂ : Type*} (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ)
    (wl wr : ℝ) : Sym2 ((Unit ⊕ W₁) ⊕ W₂) → ℝ :=
  attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr

/-- `joinBinaryWeight w₁ w₂ wl wr` is non-negative when all constituent edge weights are
non-negative. -/
lemma joinBinaryWeight_nonneg {W₁ W₂ : Type*} {w₁ : Sym2 W₁ → ℝ} {w₂ : Sym2 W₂ → ℝ}
    {wl wr : ℝ} (hw₁ : ∀ e, 0 ≤ w₁ e) (hw₂ : ∀ e, 0 ≤ w₂ e) (hwl : 0 ≤ wl) (hwr : 0 ≤ wr) :
    ∀ e : Sym2 ((Unit ⊕ W₁) ⊕ W₂), 0 ≤ joinBinaryWeight w₁ w₂ wl wr e :=
  attachWeight_nonneg (attachWeight_nonneg (fun _ ↦ le_rfl) hw₁ hwl) hw₂ hwr

/-- `joinBinaryRoot T₁ T₂ r₁ r₂` is a tree whenever `T₁` and `T₂` are trees. -/
theorem isTree_joinBinaryRoot {W₁ W₂ : Type*} {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (r₁ : W₁) (r₂ : W₂) :
    (joinBinaryRoot T₁ T₂ r₁ r₂).IsTree :=
  isTree_attachTree (isTree_attachTree isTree_bot_unit h₁ () r₁) h₂ (.inl ()) r₂

/-- Distance in `joinBinaryRoot` from any left-branch vertex `.inl (.inr x)` to the fresh root
`.inl (.inl ())`. -/
theorem treeDist_joinBinaryRoot_inl_root {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (x : W₁) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inl (.inr x)) (.inl (.inl ())) = treeDist h₁ w₁ x r₁ + wl := by
  have h1 := isTree_attachTree isTree_bot_unit h₁ () r₁
  change treeDist (isTree_attachTree h1 h₂ (.inl ()) r₂)
    (attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr)
    (.inl (.inr x)) (.inl (.inl ())) = treeDist h₁ w₁ x r₁ + wl
  rw [treeDist_attachTree_inl_inl h1 h₂,
    treeDist_attachTree_inr_inl isTree_bot_unit h₁, treeDist_self]
  ring

/-- Distance in `joinBinaryRoot` from any right-branch vertex `.inr y` to the fresh root
`.inl (.inl ())`. -/
theorem treeDist_joinBinaryRoot_inr_root {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (y : W₂) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inr y) (.inl (.inl ())) = treeDist h₂ w₂ y r₂ + wr := by
  have h1 := isTree_attachTree isTree_bot_unit h₁ () r₁
  change treeDist (isTree_attachTree h1 h₂ (.inl ()) r₂)
    (attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr)
    (.inr y) (.inl (.inl ())) = treeDist h₂ w₂ y r₂ + wr
  rw [treeDist_attachTree_inr_inl h1 h₂, treeDist_self]
  ring

/-- Distance in `joinBinaryRoot` between two left-branch vertices. -/
theorem treeDist_joinBinaryRoot_inl_inl {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (x₁ x₂ : W₁) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inl (.inr x₁)) (.inl (.inr x₂)) = treeDist h₁ w₁ x₁ x₂ := by
  have h1 := isTree_attachTree isTree_bot_unit h₁ () r₁
  change treeDist (isTree_attachTree h1 h₂ (.inl ()) r₂)
    (attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr)
    (.inl (.inr x₁)) (.inl (.inr x₂)) = treeDist h₁ w₁ x₁ x₂
  rw [treeDist_attachTree_inl_inl h1 h₂,
    treeDist_attachTree_inr_inr isTree_bot_unit h₁]

/-- Distance in `joinBinaryRoot` between two right-branch vertices. -/
theorem treeDist_joinBinaryRoot_inr_inr {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (y₁ y₂ : W₂) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inr y₁) (.inr y₂) = treeDist h₂ w₂ y₁ y₂ := by
  have h1 := isTree_attachTree isTree_bot_unit h₁ () r₁
  change treeDist (isTree_attachTree h1 h₂ (.inl ()) r₂)
    (attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr)
    (.inr y₁) (.inr y₂) = treeDist h₂ w₂ y₁ y₂
  rw [treeDist_attachTree_inr_inr h1 h₂]

/-- Distance in `joinBinaryRoot` between a left-branch vertex and a right-branch vertex. -/
theorem treeDist_joinBinaryRoot_inl_inr {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (x : W₁) (y : W₂) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inl (.inr x)) (.inr y) = (treeDist h₁ w₁ x r₁ + wl) + (treeDist h₂ w₂ y r₂ + wr) := by
  have h1 := isTree_attachTree isTree_bot_unit h₁ () r₁
  change treeDist (isTree_attachTree h1 h₂ (.inl ()) r₂)
    (attachWeight (attachWeight (fun _ ↦ 0) w₁ wl) w₂ wr)
    (.inl (.inr x)) (.inr y) = (treeDist h₁ w₁ x r₁ + wl) + (treeDist h₂ w₂ y r₂ + wr)
  rw [treeDist_attachTree_inl_inr h1 h₂,
    treeDist_attachTree_inr_inl isTree_bot_unit h₁, treeDist_self, treeDist_comm h₂]
  ring

/-- Distance in `joinBinaryRoot` between a right-branch vertex and a left-branch vertex. -/
theorem treeDist_joinBinaryRoot_inr_inl {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (r₁ : W₁) (r₂ : W₂) (w₁ : Sym2 W₁ → ℝ) (w₂ : Sym2 W₂ → ℝ) (wl wr : ℝ) (y : W₂) (x : W₁) :
    treeDist (isTree_joinBinaryRoot h₁ h₂ r₁ r₂) (joinBinaryWeight w₁ w₂ wl wr)
      (.inr y) (.inl (.inr x)) = (treeDist h₂ w₂ y r₂ + wr) + (treeDist h₁ w₁ x r₁ + wl) := by
  rw [treeDist_comm (isTree_joinBinaryRoot h₁ h₂ r₁ r₂),
    treeDist_joinBinaryRoot_inl_inr h₁ h₂]
  ring

/-- A rooted binary branch `(T, r)` is either a single-vertex tree (`Subsingleton W`) or a full
binary tree rooted at `r` (`IsFullBinaryTreeWithRoot T r`). -/
def IsBinaryBranch {W : Type*} (T : SimpleGraph W) (r : W) : Prop :=
  T.IsTree ∧ (Subsingleton W ∨ IsFullBinaryTreeWithRoot T r)

lemma isBinaryBranch_def {W : Type*} (T : SimpleGraph W) (r : W) :
    IsBinaryBranch T r = (T.IsTree ∧ (Subsingleton W ∨ IsFullBinaryTreeWithRoot T r)) := by rfl

@[simp, grind =]
lemma isBinaryBranch_iff {W : Type*} {T : SimpleGraph W} {r : W} :
    IsBinaryBranch T r ↔ T.IsTree ∧ (Subsingleton W ∨ IsFullBinaryTreeWithRoot T r) := by rfl

/-- The single-vertex tree `(⊥ : SimpleGraph Unit)` is a rooted binary branch at `()`. -/
theorem isBinaryBranch_bot_unit : IsBinaryBranch (⊥ : SimpleGraph Unit) () :=
  ⟨isTree_bot_unit, Or.inl inferInstance⟩

private lemma ncard_neighborSet_eq_zero_of_subsingleton {W : Type*} [Subsingleton W]
    (T : SimpleGraph W) (v : W) : (T.neighborSet v).ncard = 0 := by
  have h : T.neighborSet v = ∅ := by
    ext w
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    exact T.ne_of_adj hadj (Subsingleton.elim v w)
  rw [h, Set.ncard_empty]

private lemma not_isLeaf_root_of_isFullBinaryTreeWithRoot {W : Type*}
    {T : SimpleGraph W} {r : W} (hr : IsFullBinaryTreeWithRoot T r) :
    ¬ T.IsLeaf r := by
  rw [isFullBinaryTreeWithRoot_iff] at hr
  rw [isLeaf_iff_ncard_neighborSet_eq_one, hr.2.1]
  omega

private lemma isFullBinaryTreeWithRoot_joinBinaryRoot_aux {W₁ W₂ : Type*}
    [Finite W₁] [Finite W₂] {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂) :
    let T' := joinBinaryRoot T₁ T₂ r₁ r₂
    T'.IsTree ∧
    (T'.neighborSet (.inl (.inl ()))).ncard = 2 ∧
    (∀ x : W₁, (T'.IsLeaf (.inl (.inr x)) ↔ Subsingleton W₁ ∨ T₁.IsLeaf x) ∧
      (¬ T'.IsLeaf (.inl (.inr x)) → (T'.neighborSet (.inl (.inr x))).ncard = 3)) ∧
    (∀ y : W₂, (T'.IsLeaf (.inr y) ↔ Subsingleton W₂ ∨ T₂.IsLeaf y) ∧
      (¬ T'.IsLeaf (.inr y) → (T'.neighborSet (.inr y)).ncard = 3)) := by
  intro T'
  let T₀ := attachTree (⊥ : SimpleGraph Unit) T₁ () r₁
  have hroot : (T'.neighborSet (.inl (.inl ()))).ncard = 2 := by
    dsimp [T', joinBinaryRoot]
    rw [ncard_neighborSet_attachTree_inl_self, ncard_neighborSet_attachTree_inl_self]
    simp
  have hbranch₁ : ∀ x : W₁,
      (T'.IsLeaf (.inl (.inr x)) ↔ Subsingleton W₁ ∨ T₁.IsLeaf x) ∧
      (¬ T'.IsLeaf (.inl (.inr x)) → (T'.neighborSet (.inl (.inr x))).ncard = 3) := by
    intro x
    have hdeg : (T'.neighborSet (.inl (.inr x))).ncard = (T₀.neighborSet (.inr x)).ncard :=
      ncard_neighborSet_attachTree_inl_of_ne T₀ T₂ (.inl ()) r₂ Sum.inr_ne_inl
    rcases h₁.2 with hsub | hfull₁
    · have hxr₁ : x = r₁ := Subsingleton.elim x r₁
      subst hxr₁
      have hnc : (T'.neighborSet (.inl (.inr x))).ncard = 1 := by
        rw [hdeg, ncard_neighborSet_attachTree_inr_self _ _ () x,
          ncard_neighborSet_eq_zero_of_subsingleton]
      rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc]
      exact ⟨⟨fun _ ↦ Or.inl hsub, fun _ ↦ rfl⟩, fun hne ↦ (hne rfl).elim⟩
    · have hfull₁' := (isFullBinaryTreeWithRoot_iff.mp hfull₁)
      have hnot_sub : ¬ Subsingleton W₁ := by
        intro hsub
        have h0 := ncard_neighborSet_eq_zero_of_subsingleton T₁ r₁
        have h2 := hfull₁'.2.1
        omega
      by_cases hxr₁ : x = r₁
      · subst hxr₁
        have hnc : (T'.neighborSet (.inl (.inr x))).ncard = 3 := by
          rw [hdeg, ncard_neighborSet_attachTree_inr_self _ _ () x, hfull₁'.2.1]
        have hnl : ¬ T₁.IsLeaf x := not_isLeaf_root_of_isFullBinaryTreeWithRoot hfull₁
        rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc]
        exact ⟨⟨by omega, fun h ↦ (h.elim hnot_sub hnl).elim⟩, fun _ ↦ rfl⟩
      · have hnc : (T'.neighborSet (.inl (.inr x))).ncard = (T₁.neighborSet x).ncard := by
          rw [hdeg, ncard_neighborSet_attachTree_inr_of_ne _ _ () r₁ hxr₁]
        rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc, ← isLeaf_iff_ncard_neighborSet_eq_one]
        exact ⟨⟨Or.inr, fun h ↦ h.resolve_left hnot_sub⟩, fun hnl ↦ hfull₁'.2.2 x hnl hxr₁⟩
  have hbranch₂ : ∀ y : W₂,
      (T'.IsLeaf (.inr y) ↔ Subsingleton W₂ ∨ T₂.IsLeaf y) ∧
      (¬ T'.IsLeaf (.inr y) → (T'.neighborSet (.inr y)).ncard = 3) := by
    intro y
    rcases h₂.2 with hsub | hfull₂
    · have hyr₂ : y = r₂ := Subsingleton.elim y r₂
      subst hyr₂
      have hnc : (T'.neighborSet (.inr y)).ncard = 1 := by
        dsimp [T', joinBinaryRoot]
        rw [ncard_neighborSet_attachTree_inr_self T₀ T₂ (.inl () : Unit ⊕ W₁) y,
          ncard_neighborSet_eq_zero_of_subsingleton]
      rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc]
      exact ⟨⟨fun _ ↦ Or.inl hsub, fun _ ↦ rfl⟩, fun hne ↦ (hne rfl).elim⟩
    · have hfull₂' := (isFullBinaryTreeWithRoot_iff.mp hfull₂)
      have hnot_sub : ¬ Subsingleton W₂ := by
        intro hsub
        have h0 := ncard_neighborSet_eq_zero_of_subsingleton T₂ r₂
        have h2 := hfull₂'.2.1
        omega
      by_cases hyr₂ : y = r₂
      · subst hyr₂
        have hnc : (T'.neighborSet (.inr y)).ncard = 3 := by
          dsimp [T', joinBinaryRoot]
          rw [ncard_neighborSet_attachTree_inr_self T₀ T₂ (.inl () : Unit ⊕ W₁) y, hfull₂'.2.1]
        have hnl : ¬ T₂.IsLeaf y := not_isLeaf_root_of_isFullBinaryTreeWithRoot hfull₂
        rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc]
        exact ⟨⟨by omega, fun h ↦ (h.elim hnot_sub hnl).elim⟩, fun _ ↦ rfl⟩
      · have hnc : (T'.neighborSet (.inr y)).ncard = (T₂.neighborSet y).ncard := by
          dsimp [T', joinBinaryRoot]
          rw [ncard_neighborSet_attachTree_inr_of_ne T₀ T₂ (.inl () : Unit ⊕ W₁) r₂ hyr₂]
        rw [isLeaf_iff_ncard_neighborSet_eq_one, hnc, ← isLeaf_iff_ncard_neighborSet_eq_one]
        exact ⟨⟨Or.inr, fun h ↦ h.resolve_left hnot_sub⟩, fun hnl ↦ hfull₂'.2.2 y hnl hyr₂⟩
  exact ⟨isTree_joinBinaryRoot h₁.1 h₂.1 r₁ r₂, hroot, hbranch₁, hbranch₂⟩

/-- `joinBinaryRoot T₁ T₂ r₁ r₂` is always a full binary tree rooted at `.inl (.inl ())` whenever
`(T₁, r₁)` and `(T₂, r₂)` are rooted binary branches. -/
theorem isFullBinaryTreeWithRoot_joinBinaryRoot {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂) :
    IsFullBinaryTreeWithRoot (joinBinaryRoot T₁ T₂ r₁ r₂) (.inl (.inl ())) := by
  obtain ⟨htree, hroot, hbranch₁, hbranch₂⟩ := isFullBinaryTreeWithRoot_joinBinaryRoot_aux h₁ h₂
  rw [isFullBinaryTreeWithRoot_iff]
  refine ⟨htree, hroot, fun v hnl hvr ↦ ?_⟩
  rcases v with (u | x) | y
  · cases u; exact (hvr rfl).elim
  · exact (hbranch₁ x).2 hnl
  · exact (hbranch₂ y).2 hnl

/-- `joinBinaryRoot T₁ T₂ r₁ r₂` is a rooted binary branch at `.inl (.inl ())`. -/
theorem isBinaryBranch_joinBinaryRoot {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂) :
    IsBinaryBranch (joinBinaryRoot T₁ T₂ r₁ r₂) (.inl (.inl ())) :=
  ⟨isTree_joinBinaryRoot h₁.1 h₂.1 r₁ r₂, Or.inr (isFullBinaryTreeWithRoot_joinBinaryRoot h₁ h₂)⟩

/-- Leaf bijection between the disjoint sum of active branch leaves of `(T₁, r₁)` and `(T₂, r₂)`
and `(joinBinaryRoot T₁ T₂ r₁ r₂).leafSet`. -/
def joinBinaryLeafEquiv {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂) :
    ({x : W₁ | Subsingleton W₁ ∨ T₁.IsLeaf x} ⊕ {y : W₂ | Subsingleton W₂ ∨ T₂.IsLeaf y}) ≃
      (joinBinaryRoot T₁ T₂ r₁ r₂).leafSet where
  toFun
    | .inl x => ⟨.inl (.inr x.1), by
        have hx := (isFullBinaryTreeWithRoot_joinBinaryRoot_aux h₁ h₂).2.2.1 x.1
        exact mem_leafSet_iff.mpr (hx.1.mpr x.2)⟩
    | .inr y => ⟨.inr y.1, by
        have hy := (isFullBinaryTreeWithRoot_joinBinaryRoot_aux h₁ h₂).2.2.2 y.1
        exact mem_leafSet_iff.mpr (hy.1.mpr y.2)⟩
  invFun v := by
    have haux := isFullBinaryTreeWithRoot_joinBinaryRoot_aux h₁ h₂
    rcases hv : v.1 with (u | x) | y
    · exfalso
      have hleaf : (joinBinaryRoot T₁ T₂ r₁ r₂).IsLeaf (.inl (.inl ())) := by
        cases u; simpa [hv] using mem_leafSet_iff.mp v.2
      rw [isLeaf_iff_ncard_neighborSet_eq_one, haux.2.1] at hleaf
      omega
    · exact .inl ⟨x, (haux.2.2.1 x).1.mp (by simpa [hv] using mem_leafSet_iff.mp v.2)⟩
    · exact .inr ⟨y, (haux.2.2.2 y).1.mp (by simpa [hv] using mem_leafSet_iff.mp v.2)⟩
  left_inv z := by
    cases z with
    | inl x => rfl
    | inr y => rfl
  right_inv v := by
    rcases v with ⟨(u | x) | y, hv⟩
    · exfalso
      have haux := isFullBinaryTreeWithRoot_joinBinaryRoot_aux h₁ h₂
      have hleaf : (joinBinaryRoot T₁ T₂ r₁ r₂).IsLeaf (.inl (.inl ())) := by
        cases u; exact mem_leafSet_iff.mp hv
      rw [isLeaf_iff_ncard_neighborSet_eq_one, haux.2.1] at hleaf
      omega
    · rfl
    · rfl

@[simp]
lemma joinBinaryLeafEquiv_inl_val {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂)
    (x : {x : W₁ | Subsingleton W₁ ∨ T₁.IsLeaf x}) :
    (joinBinaryLeafEquiv h₁ h₂ (.inl x)).1 = .inl (.inr x.1) := by rfl

@[simp]
lemma joinBinaryLeafEquiv_inr_val {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {r₁ : W₁} {r₂ : W₂}
    (h₁ : IsBinaryBranch T₁ r₁) (h₂ : IsBinaryBranch T₂ r₂)
    (y : {y : W₂ | Subsingleton W₂ ∨ T₂.IsLeaf y}) :
    (joinBinaryLeafEquiv h₁ h₂ (.inr y)).1 = .inr y.1 := by rfl

end JoinBinaryRoot

end Papers.arxiv_2202_13844
