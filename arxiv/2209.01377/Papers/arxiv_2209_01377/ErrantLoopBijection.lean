module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.WalkSeries
public import Papers.arxiv_2209_01377.CommonNodeDigraph

/-!
# Errant-Loop Walk Expansion and Stripping Bijection

Bijective decomposition of walks and first-return cycles in a weighted directed pseudograph `V`
with a distinguished errant self-loop `e₀ : v_e ⟶ v_e` into walks in the loop-deleted subquiver
`WithoutLoopVertex V e₀` paired with loop-multiplicity specifications `LoopSpec`, supporting the
Appendix (Theorem `\label{T:PCN}`) of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.LoopSpec`, `Papers.arxiv_2209_01377.sumSpec`,
  `Papers.arxiv_2209_01377.expandPath`, `Papers.arxiv_2209_01377.stripPath`:
  expansion and stripping of errant self-loop traversals along walks.
- `Papers.arxiv_2209_01377.pathEquivLoopSpec`,
  `Papers.arxiv_2209_01377.firstReturnEquivLoopSpec`: canonical bijections on walks and
  first-return cycles at `v₀ ≠ v_e`.
- `Papers.arxiv_2209_01377.loopSpecCompEquiv`, `Papers.arxiv_2209_01377.loopSpecListEquiv`,
  `Papers.arxiv_2209_01377.loopSpecEquivUnit`, `Papers.arxiv_2209_01377.loopSpecEquivNat`:
  junction splitting, list decomposition, and `Unit`/`ℕ` specializations of `LoopSpec`.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Appendix (lines 1241–1542): errant-loop walk correspondence for Theorem `\label{T:PCN}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_01377

section Helpers

variable {V : Type*}

private def specVal {x v_e : V} [Decidable (x = v_e)]
    (s : if x = v_e then ℕ else Unit) : ℕ :=
  if h : x = v_e then cast (by simp [h]) s else 0

private def mkSpec {x v_e : V} [Decidable (x = v_e)] (k : ℕ) :
    if x = v_e then ℕ else Unit :=
  if h : x = v_e then cast (by simp [h]) k else cast (by simp [h]) ()

private lemma specVal_mkSpec {x v_e : V} [Decidable (x = v_e)] (h : x = v_e) (k : ℕ) :
    specVal (mkSpec k : if x = v_e then ℕ else Unit) = k := by
  simp only [specVal, mkSpec, dite_eq_left h, cast_cast, cast_eq]

private lemma specVal_eq_zero_of_ne {x v_e : V} [Decidable (x = v_e)] (h : x ≠ v_e)
    (s : if x = v_e then ℕ else Unit) : specVal s = 0 := by
  simp only [specVal, dite_eq_right h]

private lemma mkSpec_specVal {x v_e : V} [Decidable (x = v_e)]
    (s : if x = v_e then ℕ else Unit) : mkSpec (specVal s) = s := by
  by_cases h : x = v_e
  · simp only [mkSpec, specVal, dite_eq_left h, cast_cast, cast_eq]
  · have hs : Subsingleton (if x = v_e then ℕ else Unit) := by
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
      infer_instance
    exact @Subsingleton.elim _ hs _ _

variable [Quiver V]

private def loopPow {v_e : V} (e₀ : v_e ⟶ v_e) : ℕ → Quiver.Path v_e v_e
  | 0 => .nil
  | k + 1 => (loopPow e₀ k).cons e₀

private def loopPowAt {v_e : V} (e₀ : v_e ⟶ v_e) {x : V} (hx : x = v_e) (k : ℕ) :
    Quiver.Path x x :=
  hx.symm ▸ loopPow e₀ k

private lemma pathLen_loopPowAt (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {x : V} (hx : x = v_e) (k : ℕ) : G.pathLen (loopPowAt e₀ hx k) = k * G.len e₀ := by
  subst hx
  induction k with
  | zero => simp [loopPowAt, loopPow]
  | succ k ih =>
    change G.pathLen ((loopPow e₀ k).cons e₀) = _
    rw [G.pathLen_cons]
    change G.pathLen (loopPowAt e₀ rfl k) + G.len e₀ = _ at *
    rw [ih, Nat.add_mul, Nat.one_mul]

private lemma pathCombs_loopPowAt (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {x : V} (hx : x = v_e) (k : ℕ) : G.pathCombs (loopPowAt e₀ hx k) = k * G.combs e₀ := by
  subst hx
  induction k with
  | zero => simp [loopPowAt, loopPow]
  | succ k ih =>
    change G.pathCombs ((loopPow e₀ k).cons e₀) = _
    rw [G.pathCombs_cons]
    change G.pathCombs (loopPowAt e₀ rfl k) + G.combs e₀ = _ at *
    rw [ih, Nat.add_mul, Nat.one_mul]

private lemma filter_vertices_loopPowAt {v_e : V} (e₀ : v_e ⟶ v_e) [DecidableEq V]
    {x : V} (hx : x = v_e) (k : ℕ) :
    (loopPowAt e₀ hx k).vertices.filter (· != v_e) = [] := by
  refine List.filter_eq_nil_iff.mpr fun z hz ↦ ?_
  subst hx
  induction k with
  | zero => simpa [loopPowAt, loopPow] using hz
  | succ k ih =>
    change z ∈ ((loopPow e₀ k).cons e₀).vertices at hz
    rcases (Quiver.Path.mem_vertices_cons _ _).mp hz with h | rfl
    · exact ih h
    · simp

private lemma vertices_eq_cons_tail_dropLast_concat {α : Type*} {L : List α}
    (hL : 2 ≤ L.length) :
    L = [L.head (List.ne_nil_of_length_pos (by omega))] ++ L.tail.dropLast ++
      [L.getLast (List.ne_nil_of_length_pos (by omega))] := by
  match L, hL with
  | a :: b :: t, _ =>
    simp only [List.head_cons, List.tail_cons, List.cons_append, List.nil_append]
    conv_rhs => rw [List.getLast_cons (List.cons_ne_nil b t)]
    conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil b t)]

end Helpers

variable {V : Type*} [Quiver V] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- Specification of how many copies of a self-loop `e₀ : v_e ⟶ v_e` are inserted at each
vertex visit along a loop-free path `q` in `WithoutLoopVertex V e₀`. -/
@[expose] def LoopSpec {v_e : V} {e₀ : v_e ⟶ v_e} {a : WithoutLoopVertex V e₀} :
    ∀ {b : WithoutLoopVertex V e₀}, Quiver.Path a b → Type
  | _, .nil => if a.val = v_e then ℕ else Unit
  | b, .cons q _ => LoopSpec q × (if b.val = v_e then ℕ else Unit)

/-- Total number of errant-loop traversals prescribed by `s : LoopSpec q`. -/
def sumSpec {v_e : V} {e₀ : v_e ⟶ v_e} {a : WithoutLoopVertex V e₀} :
    ∀ {b : WithoutLoopVertex V e₀} {q : Quiver.Path a b}, LoopSpec q → ℕ
  | _, .nil, s => specVal s
  | _, .cons _ _, s => sumSpec s.1 + specVal s.2

/-- Expands a loop-free walk `q` in `WithoutLoopVertex V e₀` by inserting the prescribed numbers
of copies of the errant self-loop `e₀` at each visit to `v_e`. -/
def expandPath {v_e : V} (e₀ : v_e ⟶ v_e) {a : WithoutLoopVertex V e₀} :
    ∀ {b : WithoutLoopVertex V e₀} (q : Quiver.Path a b),
      LoopSpec q → Quiver.Path a.val b.val
  | _, .nil, s => if h : a.val = v_e then loopPowAt e₀ h (specVal s) else .nil
  | b, .cons q e, s =>
    if h : b.val = v_e then
      ((expandPath e₀ q s.1).cons e.1).comp (loopPowAt e₀ h (specVal s.2))
    else (expandPath e₀ q s.1).cons e.1

private def addLoopSigma {v_e : V} {e₀ : v_e ⟶ v_e}
    {a b c : WithoutLoopVertex V e₀} (hbc : b = c) (k : ℕ)
    (r : (q : Quiver.Path a b) × LoopSpec q) : (q : Quiver.Path a c) × LoopSpec q := by
  subst hbc
  rcases r with ⟨q, s⟩
  cases q with
  | nil => exact ⟨.nil, mkSpec (specVal s + k)⟩
  | cons q e => exact ⟨.cons q e, (s.1, mkSpec (specVal s.2 + k))⟩

/-- Strips all traversals of the errant self-loop `e₀` from a walk in `V`, producing a walk in
`WithoutLoopVertex V e₀` together with its `LoopSpec`. -/
def stripPath {v_e : V} (e₀ : v_e ⟶ v_e) (u : V) :
    ∀ {v : V}, Quiver.Path u v →
      (q : Quiver.Path (⟨u⟩ : WithoutLoopVertex V e₀) ⟨v⟩) × LoopSpec q
  | _, .nil => ⟨.nil, (mkSpec 0 : if u = v_e then ℕ else Unit)⟩
  | v, .cons (b := w) p e =>
    let r := stripPath e₀ u p
    if he : isLoopArc e₀ w v e = true then
      let hex := eq_of_isLoopArc_true he
      addLoopSigma
        (congrArg WithoutLoopVertex.mk (hex.choose.trans hex.choose_spec.choose.symm)) 1 r
    else
      ⟨r.1.cons ⟨e, Bool.eq_false_iff.mpr he⟩,
        (r.2, (mkSpec 0 : if v = v_e then ℕ else Unit))⟩

private lemma expandPath_addLoopSigma_one {v_e : V} (e₀ : v_e ⟶ v_e)
    {u w v : V} (hw : w = v_e) (hv : v = v_e) {e : w ⟶ v} (he : castHom hw hv e = e₀)
    (r : (q : Quiver.Path (⟨u⟩ : WithoutLoopVertex V e₀) ⟨w⟩) × LoopSpec q) :
    let res := addLoopSigma (congrArg WithoutLoopVertex.mk (hw.trans hv.symm)) 1 r
    expandPath e₀ res.1 res.2 = (expandPath e₀ r.1 r.2).cons e := by
  subst hw hv
  simp only [castHom_rfl] at he
  rw [he]
  rcases r with ⟨q, s⟩
  cases q with
  | nil => simp only [addLoopSigma, expandPath, specVal_mkSpec]; rfl
  | cons q' e' =>
    rcases s with ⟨sq, sb⟩
    simp only [addLoopSigma, expandPath, specVal_mkSpec]
    change (((expandPath e₀ q' sq).cons e'.1).comp ((loopPow e₀ (specVal sb)).cons e₀)) = _
    rw [Quiver.Path.comp_cons]
    rfl

private lemma stripPath_cons_loop {v_e : V} (e₀ : v_e ⟶ v_e) {u w v : V}
    (hw : w = v_e) (hv : v = v_e) {e : w ⟶ v} (he : castHom hw hv e = e₀)
    (p : Quiver.Path u w) : stripPath e₀ u (p.cons e) =
      addLoopSigma (congrArg WithoutLoopVertex.mk (hw.trans hv.symm)) 1 (stripPath e₀ u p) := by
  have htrue : isLoopArc e₀ w v e = true := by
    subst hw hv; simp only [castHom_rfl] at he; rw [he]; exact isLoopArc_self e₀
  simp only [stripPath, dite_eq_left htrue]

private lemma stripPath_cons_not_loop {v_e : V} (e₀ : v_e ⟶ v_e) {u w v : V}
    {e : w ⟶ v} (he : isLoopArc e₀ w v e = false) (p : Quiver.Path u w) :
    stripPath e₀ u (p.cons e) = ⟨(stripPath e₀ u p).1.cons ⟨e, he⟩,
      ((stripPath e₀ u p).2, (mkSpec 0 : if v = v_e then ℕ else Unit))⟩ := by
  simp only [stripPath, dite_eq_right (by simp [he] : ¬ (isLoopArc e₀ w v e = true))]

private lemma stripPath_comp_loopPowAt {v_e : V} (e₀ : v_e ⟶ v_e) {u x : V}
    (hx : x = v_e) (p : Quiver.Path u x) (k : ℕ) :
    stripPath e₀ u (p.comp (loopPowAt e₀ hx k)) = addLoopSigma rfl k (stripPath e₀ u p) := by
  subst hx
  induction k with
  | zero =>
    change stripPath e₀ u (p.comp .nil) = _
    rw [Quiver.Path.comp_nil]
    rcases stripPath e₀ u p with ⟨q, s⟩
    cases q with
    | nil => simp only [addLoopSigma, add_zero]; congr 1; exact (mkSpec_specVal s).symm
    | cons _ _ => rcases s with ⟨_, _⟩; simp [addLoopSigma, mkSpec_specVal]
  | succ k ih =>
    change stripPath e₀ u ((p.comp (loopPow e₀ k)).cons e₀) = _
    rw [stripPath_cons_loop e₀ rfl rfl rfl]
    change addLoopSigma rfl 1 (stripPath e₀ u (p.comp (loopPowAt e₀ rfl k))) = _
    rw [ih]
    rcases stripPath e₀ u p with ⟨q, s⟩
    cases q <;> simp [addLoopSigma, specVal_mkSpec, add_assoc]

theorem expandPath_stripPath {v_e : V} (e₀ : v_e ⟶ v_e) {u v : V} (p : Quiver.Path u v) :
    expandPath e₀ (stripPath e₀ u p).1 (stripPath e₀ u p).2 = p := by
  induction p with
  | nil =>
    simp only [stripPath, expandPath]
    split_ifs with h
    · rw [specVal_mkSpec h]; subst h; rfl
    · rfl
  | @cons w v p e ih =>
    by_cases he : isLoopArc e₀ w v e = true
    · obtain ⟨hw, hv, hcast⟩ := eq_of_isLoopArc_true he
      rw [stripPath_cons_loop e₀ hw hv hcast p, expandPath_addLoopSigma_one e₀ hw hv hcast, ih]
    · rw [stripPath_cons_not_loop e₀ (Bool.eq_false_iff.mpr he) p]
      simp only [expandPath, ih]
      split_ifs with h
      · rw [specVal_mkSpec h]; subst h; rfl
      · rfl

theorem stripPath_expandPath {v_e : V} (e₀ : v_e ⟶ v_e)
    {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b) (s : LoopSpec q) :
    stripPath e₀ a.val (expandPath e₀ q s) = ⟨q, s⟩ := by
  induction q with
  | nil =>
    simp only [expandPath]
    split_ifs with h
    · rw [← Quiver.Path.nil_comp (loopPowAt e₀ h (specVal s)), stripPath_comp_loopPowAt]
      simp only [stripPath, addLoopSigma, specVal_mkSpec h, zero_add]
      congr 1; exact mkSpec_specVal s
    · simp only [stripPath, ← specVal_eq_zero_of_ne h s]; congr 1; exact mkSpec_specVal s
  | @cons w b q e ih =>
    rcases s with ⟨sq, sb⟩
    have hstep : stripPath e₀ a.val ((expandPath e₀ q sq).cons e.1) =
        ⟨q.cons e, (sq, mkSpec 0)⟩ := by
      rw [stripPath_cons_not_loop e₀ e.2]
      generalize hr : stripPath e₀ _ _ = r
      rw [ih sq] at hr
      subst hr
      rfl
    simp only [expandPath]
    split_ifs with h
    · rw [stripPath_comp_loopPowAt, hstep]
      simp [addLoopSigma, specVal_mkSpec h, mkSpec_specVal]
    · rw [hstep, ← specVal_eq_zero_of_ne h sb, mkSpec_specVal]

/-- Canonical bijection between walks in `V` and pairs `(q, s)` of a loop-free walk `q` in
`WithoutLoopVertex V e₀` and a `LoopSpec q`. -/
@[expose] def pathEquivLoopSpec {v_e : V} (e₀ : v_e ⟶ v_e) (u v : V) :
    Quiver.Path u v ≃ (q : Quiver.Path (⟨u⟩ : WithoutLoopVertex V e₀) ⟨v⟩) × LoopSpec q :=
  ⟨stripPath e₀ u, fun x ↦ expandPath e₀ x.1 x.2,
    expandPath_stripPath e₀, fun x ↦ stripPath_expandPath e₀ x.1 x.2⟩

@[simp] theorem pathEquivLoopSpec_apply {v_e : V} (e₀ : v_e ⟶ v_e) {u v : V}
    (p : Quiver.Path u v) : pathEquivLoopSpec e₀ u v p = stripPath e₀ u p := rfl

@[simp] theorem pathEquivLoopSpec_symm_apply {v_e : V} (e₀ : v_e ⟶ v_e) {u v : V}
    (x : (q : Quiver.Path (⟨u⟩ : WithoutLoopVertex V e₀) ⟨v⟩) × LoopSpec q) :
    (pathEquivLoopSpec e₀ u v).symm x = expandPath e₀ x.1 x.2 := rfl

/-- Weighted length of an expanded walk decomposes into loop-free length plus errant-loop
multiplicity times `G.len e₀`. -/
theorem pathLen_expandPath (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b) (s : LoopSpec q) :
    G.pathLen (expandPath e₀ q s) = (G.withoutLoop e₀).pathLen q + sumSpec s * G.len e₀ := by
  induction q with
  | nil =>
    simp only [expandPath, sumSpec, WeightedQuiver.pathLen_nil, zero_add]
    split_ifs with h
    · exact pathLen_loopPowAt G e₀ h (specVal s)
    · rw [specVal_eq_zero_of_ne h s]; simp
  | @cons w b q e ih =>
    rcases s with ⟨sq, sb⟩
    simp only [expandPath, sumSpec, WeightedQuiver.pathLen_cons]
    have hlen : (G.withoutLoop e₀).len e = G.len e.1 := rfl
    split_ifs with h
    · rw [G.pathLen_comp, G.pathLen_cons, pathLen_loopPowAt G e₀ h, ih sq, hlen, Nat.add_mul]
      omega
    · rw [G.pathLen_cons, ih sq, specVal_eq_zero_of_ne h sb, hlen]
      simp; omega

/-- Comb count of an expanded walk decomposes into loop-free combs plus errant-loop multiplicity
times `G.combs e₀`. -/
theorem pathCombs_expandPath (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b) (s : LoopSpec q) :
    G.pathCombs (expandPath e₀ q s) =
      (G.withoutLoop e₀).pathCombs q + sumSpec s * G.combs e₀ := by
  induction q with
  | nil =>
    simp only [expandPath, sumSpec, WeightedQuiver.pathCombs_nil, zero_add]
    split_ifs with h
    · exact pathCombs_loopPowAt G e₀ h (specVal s)
    · rw [specVal_eq_zero_of_ne h s]; simp
  | @cons w b q e ih =>
    rcases s with ⟨sq, sb⟩
    simp only [expandPath, sumSpec, WeightedQuiver.pathCombs_cons]
    have hcombs : (G.withoutLoop e₀).combs e = G.combs e.1 := rfl
    split_ifs with h
    · rw [G.pathCombs_comp, G.pathCombs_cons, pathCombs_loopPowAt G e₀ h, ih sq, hcombs,
        Nat.add_mul]
      omega
    · rw [G.pathCombs_cons, ih sq, specVal_eq_zero_of_ne h sb, hcombs]
      simp; omega

private lemma vertices_filter_expandPath {v_e : V} (e₀ : v_e ⟶ v_e)
    {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b) (s : LoopSpec q) :
    (expandPath e₀ q s).vertices.filter (· != v_e) =
      (q.vertices.map WithoutLoopVertex.val).filter (· != v_e) := by
  induction q with
  | nil =>
    simp only [expandPath, Quiver.Path.vertices_nil, List.map_cons, List.map_nil]
    split_ifs with h
    · rw [filter_vertices_loopPowAt e₀ h]; simp [h]
    · rfl
  | @cons w b q e ih =>
    rcases s with ⟨sq, sb⟩
    simp only [expandPath, Quiver.Path.vertices_cons, List.concat_eq_append, List.map_append,
      List.map_cons, List.map_nil, List.filter_append]
    split_ifs with h
    · rw [Quiver.Path.vertices_comp, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil b.val []), List.dropLast_singleton,
        List.append_nil, List.filter_append, ih sq, filter_vertices_loopPowAt e₀ h]
      simp [h]
    · rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.filter_append, ih sq]

private lemma length_pos_expandPath_iff {v_e : V} (e₀ : v_e ⟶ v_e) {a b : WithoutLoopVertex V e₀}
    (ha : a.val ≠ v_e) (q : Quiver.Path a b) (s : LoopSpec q) :
    0 < (expandPath e₀ q s).length ↔ 0 < q.length := by
  cases q with
  | nil => simp [expandPath, dite_eq_right ha]
  | cons q e =>
    simp only [expandPath, Quiver.Path.length_cons, Nat.succ_pos, iff_true]
    split_ifs <;> simp [Quiver.Path.length_comp, Quiver.Path.length_cons]

private lemma notMem_tail_dropLast_expandPath_iff {v_e : V} (e₀ : v_e ⟶ v_e)
    {a b : WithoutLoopVertex V e₀} (ha : a.val ≠ v_e) (hb : b.val ≠ v_e)
    (q : Quiver.Path a b) (s : LoopSpec q) {x : V} (hx : x ≠ v_e) :
    x ∈ (expandPath e₀ q s).vertices.tail.dropLast ↔
      (⟨x⟩ : WithoutLoopVertex V e₀) ∈ q.vertices.tail.dropLast := by
  rcases Nat.eq_zero_or_pos q.length with hq0 | hqpos
  · have hp0 : (expandPath e₀ q s).length = 0 := by
      by_contra hpos
      have := (length_pos_expandPath_iff e₀ ha q s).mp (Nat.pos_of_ne_zero hpos)
      omega
    have hd1 : (expandPath e₀ q s).vertices.tail.dropLast = [] := List.dropLast_eq_nil_iff.mpr
      (by rw [List.length_tail, Quiver.Path.vertices_length, hp0]; omega)
    have hd2 : q.vertices.tail.dropLast = [] := List.dropLast_eq_nil_iff.mpr
      (by rw [List.length_tail, Quiver.Path.vertices_length, hq0]; omega)
    simp [hd1, hd2]
  · have hppos : 0 < (expandPath e₀ q s).length :=
      (length_pos_expandPath_iff e₀ ha q s).mpr hqpos
    have hvf := vertices_filter_expandPath e₀ q s
    have h1 := vertices_eq_cons_tail_dropLast_concat (L := (expandPath e₀ q s).vertices)
      (by rw [Quiver.Path.vertices_length]; omega)
    have h2 := vertices_eq_cons_tail_dropLast_concat (L := q.vertices)
      (by rw [Quiver.Path.vertices_length]; omega)
    simp only [Quiver.Path.vertices_head_eq, Quiver.Path.vertices_getLast] at h1 h2
    have h2' : q.vertices.map WithoutLoopVertex.val =
        [a.val] ++ q.vertices.tail.dropLast.map WithoutLoopVertex.val ++ [b.val] := by
      conv_lhs => rw [h2]
      simp only [List.map_append, List.map_cons, List.map_nil]
    rw [h1, h2', List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.filter_cons_of_pos (by simp [ha]), List.filter_nil,
      List.filter_cons_of_pos (by simp [hb]), List.filter_nil,
      List.append_assoc, List.append_assoc] at hvf
    have hmid := List.append_cancel_right (List.append_cancel_left hvf)
    have hmem : x ∈ (expandPath e₀ q s).vertices.tail.dropLast.filter (· != v_e) ↔
        x ∈ (q.vertices.tail.dropLast.map WithoutLoopVertex.val).filter (· != v_e) := by
      rw [hmid]
    simp only [List.mem_filter, show (x != v_e) = true by simp [hx], and_true,
      List.mem_map] at hmem
    exact hmem.trans ⟨fun ⟨w, hw, hwval⟩ ↦ WithoutLoopVertex.ext hwval ▸ hw, fun h ↦ ⟨⟨x⟩, h, rfl⟩⟩

/-- First-return cycles at `v₀ ≠ v_e` in `V` correspond bijectively to pairs `(c', s)` of a
first-return cycle `c'` at `⟨v₀⟩` in `WithoutLoopVertex V e₀` and a `LoopSpec c'.1`. -/
def firstReturnEquivLoopSpec {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ : V} (hne : v_e ≠ v₀) :
    FirstReturnCycle v₀ ≃
      (c' : FirstReturnCycle (⟨v₀⟩ : WithoutLoopVertex V e₀)) × LoopSpec c'.1 where
  toFun c :=
    let x := pathEquivLoopSpec e₀ v₀ v₀ c.1
    have hinv : expandPath e₀ x.1 x.2 = c.1 := (pathEquivLoopSpec e₀ v₀ v₀).left_inv c.1
    ⟨⟨x.1, (length_pos_expandPath_iff e₀ hne.symm x.1 x.2).mp (hinv.symm ▸ c.length_pos),
      fun h ↦ c.notMem_internal (hinv.symm ▸
        (notMem_tail_dropLast_expandPath_iff e₀ hne.symm hne.symm x.1 x.2 hne.symm).mpr h)⟩,
      x.2⟩
  invFun x :=
    ⟨expandPath e₀ x.1.1 x.2, (length_pos_expandPath_iff e₀ hne.symm x.1.1 x.2).mpr x.1.length_pos,
      fun h ↦ x.1.notMem_internal ((notMem_tail_dropLast_expandPath_iff e₀ hne.symm hne.symm
        x.1.1 x.2 hne.symm).mp h)⟩
  left_inv c := Subtype.ext ((pathEquivLoopSpec e₀ v₀ v₀).left_inv c.1)
  right_inv := fun ⟨c', s⟩ ↦
    let ⟨h1, h2⟩ := Sigma.ext_iff.mp ((pathEquivLoopSpec e₀ v₀ v₀).right_inv ⟨c'.1, s⟩)
    Sigma.ext (Subtype.ext h1) h2

theorem firstReturnEquivLoopSpec_symm_val {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ : V}
    (hne : v_e ≠ v₀) (x : (c' : FirstReturnCycle (⟨v₀⟩ : WithoutLoopVertex V e₀)) ×
      LoopSpec c'.1) :
    ((firstReturnEquivLoopSpec e₀ hne).symm x).1 = expandPath e₀ x.1.1 x.2 := by rfl

/-- Equivalence between `LoopSpec (p.comp q)` and `LoopSpec p × LoopSpec q` at any junction
`b` with `b.val ≠ v_e`. -/
def loopSpecCompEquiv {v_e : V} {e₀ : v_e ⟶ v_e}
    {a b c : WithoutLoopVertex V e₀} (hb : b.val ≠ v_e)
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    LoopSpec (p.comp q) ≃ LoopSpec p × LoopSpec q :=
  match q with
  | .nil =>
    ⟨fun sp ↦ (sp, (mkSpec 0 : if b.val = v_e then ℕ else Unit)), fun x ↦ x.1, fun _ ↦ rfl,
      fun ⟨_, sb⟩ ↦ Prod.ext rfl (by
        dsimp only [LoopSpec] at sb ⊢
        rw [← specVal_eq_zero_of_ne hb sb, mkSpec_specVal])⟩
  | .cons q' _ =>
    (Equiv.prodCongr (loopSpecCompEquiv hb p q') (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- `loopSpecCompEquiv` preserves total `sumSpec`. -/
@[simp] theorem sumSpec_loopSpecCompEquiv {v_e : V} {e₀ : v_e ⟶ v_e}
    {a b c : WithoutLoopVertex V e₀} (hb : b.val ≠ v_e)
    (p : Quiver.Path a b) (q : Quiver.Path b c) (s : LoopSpec (p.comp q)) :
    sumSpec (loopSpecCompEquiv hb p q s).1 + sumSpec (loopSpecCompEquiv hb p q s).2 =
      sumSpec s := by
  induction q with
  | nil =>
    change sumSpec s + specVal (mkSpec 0 : if b.val = v_e then ℕ else Unit) = sumSpec s
    rw [specVal_eq_zero_of_ne hb, add_zero]
  | cons q' _ ih =>
    rcases s with ⟨sq, sc⟩
    have hih := ih sq
    change sumSpec (loopSpecCompEquiv hb p q' sq).1 +
      (sumSpec (loopSpecCompEquiv hb p q' sq).2 + specVal sc) = sumSpec sq + specVal sc
    omega

/-- `loopSpecCompEquiv.symm` preserves total `sumSpec`. -/
@[simp] theorem sumSpec_loopSpecCompEquiv_symm {v_e : V} {e₀ : v_e ⟶ v_e}
    {a b c : WithoutLoopVertex V e₀} (hb : b.val ≠ v_e)
    (p : Quiver.Path a b) (q : Quiver.Path b c) (sp : LoopSpec p) (sq : LoopSpec q) :
    sumSpec ((loopSpecCompEquiv hb p q).symm (sp, sq)) = sumSpec sp + sumSpec sq := by
  have h := sumSpec_loopSpecCompEquiv hb p q ((loopSpecCompEquiv hb p q).symm (sp, sq))
  rw [(loopSpecCompEquiv hb p q).apply_symm_apply] at h
  exact h.symm

private def loopSpecListToFun {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p) :
    (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)) →
      LoopSpec (WeightedQuiver.listFirstReturnToWalk
        (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val)) →
      List ((r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1)
  | [], _ => []
  | r :: L', s =>
    let pair := loopSpecCompEquiv (v_e := v_e) (e₀ := e₀) hne.symm r.1.1
      (WeightedQuiver.listFirstReturnToWalk (⟨v_p⟩ : WithoutLoopVertex V e₀)
        (L'.map Subtype.val)) s
    ⟨r, pair.1⟩ :: loopSpecListToFun hne L' pair.2

private def loopSpecListInvFun {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p) :
    List ((r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1) →
      (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)) ×
        LoopSpec (WeightedQuiver.listFirstReturnToWalk
          (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val))
  | [] => ⟨[], (mkSpec 0 : if v_p = v_e then ℕ else Unit)⟩
  | ⟨r, sr⟩ :: rest =>
    let prev := loopSpecListInvFun hne rest
    ⟨r :: prev.1, (loopSpecCompEquiv (v_e := v_e) (e₀ := e₀) hne.symm r.1.1
      (WeightedQuiver.listFirstReturnToWalk
        (⟨v_p⟩ : WithoutLoopVertex V e₀) (prev.1.map Subtype.val))).symm (sr, prev.2)⟩

private lemma loopSpecList_left_inv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p)
    (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩))
    (s : LoopSpec (WeightedQuiver.listFirstReturnToWalk
      (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val))) :
    loopSpecListInvFun hne (loopSpecListToFun hne L s) = ⟨L, s⟩ := by
  revert s
  induction L with
  | nil =>
    intro s
    rw [loopSpecListToFun, loopSpecListInvFun]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (mkSpec 0 : if v_p = v_e then ℕ else Unit) = (s : if v_p = v_e then ℕ else Unit)
    rw [← specVal_eq_zero_of_ne hne.symm (s : if v_p = v_e then ℕ else Unit)]
    exact mkSpec_specVal (s : if v_p = v_e then ℕ else Unit)
  | cons r L' ih =>
    intro s
    rw [loopSpecListToFun, loopSpecListInvFun]
    set m := WeightedQuiver.listFirstReturnToWalk
      (⟨v_p⟩ : WithoutLoopVertex V e₀) (L'.map Subtype.val)
    have ih' := ih (loopSpecCompEquiv (v_e := v_e) (e₀ := e₀) hne.symm r.1.1 m s).2
    generalize loopSpecListInvFun hne
      (loopSpecListToFun hne L' (loopSpecCompEquiv hne.symm r.1.1 m s).2) = prev at ih' ⊢
    obtain ⟨L'', s''⟩ := prev
    obtain ⟨hL, hs⟩ := Sigma.ext_iff.mp ih'
    dsimp only at hL
    subst hL
    rw [eq_of_heq hs]
    congr 1
    exact (loopSpecCompEquiv (v_e := v_e) (e₀ := e₀) hne.symm r.1.1 m).left_inv s

private lemma loopSpecList_right_inv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p)
    (L : List ((r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1)) :
    loopSpecListToFun hne (loopSpecListInvFun hne L).1 (loopSpecListInvFun hne L).2 = L := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨r, sr⟩
    rw [loopSpecListInvFun, loopSpecListToFun]
    dsimp only
    simp only [Equiv.apply_symm_apply]
    exact congrArg (⟨r, sr⟩ :: ·) ih

private lemma map_fst_loopSpecListToFun {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hne : v_e ≠ v_p) (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩))
    (s : LoopSpec (WeightedQuiver.listFirstReturnToWalk
      (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val))) :
    (loopSpecListToFun hne L s).map Sigma.fst = L := by
  induction L with
  | nil => rfl
  | cons r _ ih => rw [loopSpecListToFun, List.map_cons]; exact congrArg (r :: ·) (ih _)

/-- Decomposes a `LoopSpec` on a concatenated list of inner cycles into a list of inner cycles
paired with individual `LoopSpec`s, when `v_e ≠ v_p`. -/
def loopSpecListEquiv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p) :
    (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)) ×
      LoopSpec (WeightedQuiver.listFirstReturnToWalk
        (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val)) ≃
    List ((r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1) :=
  ⟨fun x ↦ loopSpecListToFun hne x.1 x.2, loopSpecListInvFun hne,
    fun x ↦ loopSpecList_left_inv hne x.1 x.2, loopSpecList_right_inv hne⟩

theorem fst_loopSpecListEquiv_symm {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V} (hne : v_e ≠ v_p)
    (L : List ((r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1)) :
    ((loopSpecListEquiv hne).symm L).1 = L.map Sigma.fst := by
  have h := map_fst_loopSpecListToFun hne ((loopSpecListEquiv hne).symm L).1
    ((loopSpecListEquiv hne).symm L).2
  change ((loopSpecListEquiv hne) ((loopSpecListEquiv hne).symm L)).map Sigma.fst = _ at h
  rw [(loopSpecListEquiv hne).apply_symm_apply] at h
  exact h.symm

@[simp] theorem sumSpec_loopSpecListEquiv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hne : v_e ≠ v_p)
    (x : (L : List (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)) ×
      LoopSpec (WeightedQuiver.listFirstReturnToWalk
        (⟨v_p⟩ : WithoutLoopVertex V e₀) (L.map Subtype.val))) :
    listLen (fun y : (r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) × LoopSpec r.1.1 ↦
      sumSpec y.2) (loopSpecListEquiv hne x) = sumSpec x.2 := by
  rcases x with ⟨L, s⟩
  change listLen _ (loopSpecListToFun hne L s) = sumSpec s
  induction L with
  | nil => exact (specVal_eq_zero_of_ne hne.symm s).symm
  | cons r L' ih =>
    rw [loopSpecListToFun, listLen_cons, ih]
    exact sumSpec_loopSpecCompEquiv hne.symm r.1.1 _ s

/-- When `⟨v_e⟩ ∉ q.vertices`, `LoopSpec q` is canonically equivalent to `Unit`. -/
def loopSpecEquivUnit {v_e : V} {e₀ : v_e ⟶ v_e} :
    ∀ {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b),
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ q.vertices → LoopSpec q ≃ Unit
  | a, _, .nil, hq =>
    have ha : a.val ≠ v_e := fun h ↦ hq (by
      rw [WithoutLoopVertex.ext h, Quiver.Path.vertices_nil]; exact List.mem_singleton_self _)
    ⟨fun _ ↦ (), fun _ ↦ (mkSpec 0 : if a.val = v_e then ℕ else Unit), fun s ↦ by
      dsimp only [LoopSpec] at s ⊢; rw [← specVal_eq_zero_of_ne ha s, mkSpec_specVal], fun _ ↦ rfl⟩
  | _, b, .cons q e, hq =>
    have hq' : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ q.vertices :=
      fun h ↦ hq ((Quiver.Path.mem_vertices_cons q e).mpr (Or.inl h))
    have hb : b.val ≠ v_e := fun h ↦
      hq ((Quiver.Path.mem_vertices_cons q e).mpr (Or.inr (WithoutLoopVertex.ext h).symm))
    let eUnit : (if b.val = v_e then ℕ else Unit) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ mkSpec 0, fun s ↦ by
        rw [← specVal_eq_zero_of_ne hb s, mkSpec_specVal], fun _ ↦ rfl⟩
    (Equiv.prodCongr (loopSpecEquivUnit q hq') eUnit).trans (Equiv.prodPUnit Unit)

@[simp] theorem sumSpec_eq_zero_of_notMem {v_e : V} {e₀ : v_e ⟶ v_e} :
    ∀ {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b),
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ q.vertices → ∀ s : LoopSpec q, sumSpec s = 0
  | a, _, .nil, hq, s => specVal_eq_zero_of_ne (fun h ↦ hq (by
      rw [WithoutLoopVertex.ext h, Quiver.Path.vertices_nil]; exact List.mem_singleton_self _)) s
  | _, b, .cons q e, hq, s =>
    have hq' : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ q.vertices :=
      fun h ↦ hq ((Quiver.Path.mem_vertices_cons q e).mpr (Or.inl h))
    have hb : b.val ≠ v_e := fun h ↦
      hq ((Quiver.Path.mem_vertices_cons q e).mpr (Or.inr (WithoutLoopVertex.ext h).symm))
    by simp [sumSpec, sumSpec_eq_zero_of_notMem q hq' s.1, specVal_eq_zero_of_ne hb s.2]

/-- When `q` visits `⟨v_e⟩` exactly once (`q.vertices.count ⟨v_e⟩ = 1`), `LoopSpec q` is
canonically equivalent to `ℕ`. -/
def loopSpecEquivNat {v_e : V} {e₀ : v_e ⟶ v_e} :
    ∀ {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b),
      q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) = 1 → LoopSpec q ≃ ℕ
  | a, _, .nil, hq =>
    have ha : a.val = v_e := by
      simp only [Quiver.Path.vertices_nil, List.count_singleton, beq_iff_eq] at hq
      split_ifs at hq with he; exact congrArg WithoutLoopVertex.val he
    ⟨specVal, mkSpec, mkSpec_specVal, specVal_mkSpec ha⟩
  | _, b, .cons q _, hq =>
    let x : WithoutLoopVertex V e₀ := ⟨v_e⟩
    have hcnt : q.vertices.count x + ([b].count x) = 1 := by
      simpa [Quiver.Path.vertices_cons, List.concat_eq_append, List.count_append] using hq
    if hb : b = x then
      have hb_val : b.val = v_e := congrArg WithoutLoopVertex.val hb
      have hnot : x ∉ q.vertices := by
        simp only [List.count_singleton, beq_iff_eq,
          ite_eq_left_iff.mpr (fun hc ↦ absurd hb hc)] at hcnt
        exact List.count_eq_zero.mp (by omega)
      (Equiv.prodCongr (loopSpecEquivUnit q hnot)
        ⟨specVal, mkSpec, mkSpec_specVal, specVal_mkSpec hb_val⟩).trans (Equiv.punitProd ℕ)
    else
      have hb_val : b.val ≠ v_e := fun h ↦ hb (WithoutLoopVertex.ext h)
      have hq' : q.vertices.count x = 1 := by
        simp only [List.count_singleton, beq_iff_eq,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hb)] at hcnt
        omega
      let eB : (if b.val = v_e then ℕ else Unit) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ mkSpec 0, fun s ↦ by
          rw [← specVal_eq_zero_of_ne hb_val s, mkSpec_specVal], fun _ ↦ rfl⟩
      (Equiv.prodCongr (loopSpecEquivNat q hq') eB).trans (Equiv.prodPUnit ℕ)

@[simp] theorem sumSpec_loopSpecEquivNat {v_e : V} {e₀ : v_e ⟶ v_e} :
    ∀ {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b)
      (hq : q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) = 1) (s : LoopSpec q),
      sumSpec s = loopSpecEquivNat q hq s
  | _, _, .nil, hq, s => by rw [loopSpecEquivNat]; rfl
  | _, b, .cons q _, hq, s => by
    rcases s with ⟨sq, sb⟩
    rw [loopSpecEquivNat]
    dsimp only
    by_cases hb : b = (⟨v_e⟩ : WithoutLoopVertex V e₀)
    · have hnot : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ q.vertices := by
        have hcnt : q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) + 1 = 1 := by
          simpa [Quiver.Path.vertices_cons, List.concat_eq_append, List.count_append, hb] using hq
        exact List.count_eq_zero.mp (by omega)
      simp [hb, sumSpec, sumSpec_eq_zero_of_notMem q hnot sq]; rfl
    · have hb_val : b.val ≠ v_e := fun h ↦ hb (WithoutLoopVertex.ext h)
      have hq' : q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) = 1 := by
        have hcnt : q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) + 0 = 1 := by
          simpa [Quiver.Path.vertices_cons, List.concat_eq_append, List.count_append, hb] using hq
        omega
      simp [hb, sumSpec, sumSpec_loopSpecEquivNat q hq' sq, specVal_eq_zero_of_ne hb_val sb]; rfl

/-- `sumSpec` recovers `k` on `(loopSpecEquivNat q hq).symm k`. -/
theorem sumSpec_loopSpecEquivNat_symm {v_e : V} {e₀ : v_e ⟶ v_e}
    {a b : WithoutLoopVertex V e₀} (q : Quiver.Path a b)
    (hq : q.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) = 1) (k : ℕ) :
    sumSpec ((loopSpecEquivNat q hq).symm k) = k := by
  rw [sumSpec_loopSpecEquivNat q hq, (loopSpecEquivNat q hq).apply_symm_apply]

end Papers.arxiv_2209_01377
