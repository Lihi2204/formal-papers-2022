module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths without up--down--left", arXiv:2203.10516 (v1),
https://arxiv.org/abs/2203.10516. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Sym2

/-!
# Skew Dyck Paths, Non-Self-Overlapping Lattice Walks, and Layer Automata

Combinatorial foundations for skew Dyck paths with and without contiguous `up--down--left`
(`up--down--red`) subwords, following Helmut Prodinger, *Skew Dyck paths without up--down--left*,
`arXiv:2203.10516v1`.

## Main declarations

- **Geometric 2D skew Dyck lattice walks**:
  - `SkewDyckGeomStep`, `SkewDyckGeomStep.toVec`: elementary planar
    steps `.up ↦ (1, 1)`, `.down ↦ (1, -1)`, and `.left ↦ (-1, -1)` in `ℤ × ℤ`.
  - `Papers.arxiv_2203_10516.skewDyckVertices`, `Papers.arxiv_2203_10516.skewDyckEndPoint`,
    `skewDyckEdges`: vertex trace, endpoint, and traversed undirected unit diagonal
    segments in `Sym2 (ℤ × ℤ)`.
  - `IsNonNegativeGeomWalk`, `AvoidsGeomOverlapSubword`,
    `Papers.arxiv_2203_10516.nodup_skewDyckEdges_iff_nodup_skewDyckVertices`,
    `nodup_skewDyckEdges_iff_avoidsGeomOverlapSubword`: non-negativity and exact
    equivalence between edge non-self-overlapping, vertex simplicity, and avoidance of contiguous
    `[.up, .left]` and `[.left, .up]` subwords.
  - `Papers.arxiv_2203_10516.countGeomUDL`, `Papers.arxiv_2203_10516.AvoidsGeomUDL`,
    `avoidsGeomUDL_iff_countGeomUDL_eq_zero`, `GeometricSkewDyckPath`:
    counting/avoiding contiguous `[.up, .down, .left]` subwords and finite types of geometric skew
    Dyck paths of length `m` ending at height `k`.
- **Red-black Dyck step model and bijections**:
  - `Papers.arxiv_2203_10516.SkewDyckStep`, `Papers.arxiv_2203_10516.skewDyckGeomEquivStep`,
    `skewStepDelta`, `skewHeights`, `skewEndHeight`,
    `Papers.arxiv_2203_10516.AvoidsOverlapPair`, `Papers.arxiv_2203_10516.IsValidSkewDyckWord`,
    `countUDL`, `AvoidsUDL`: red-black Dyck encoding replacing left
    steps `(-1, -1)` by red down-steps `(1, -1)`.
  - `Papers.arxiv_2203_10516.PartialSkewDyckPath`, `Papers.arxiv_2203_10516.AvoidUDLSkewDyckPath`,
    `Papers.arxiv_2203_10516.SkewDyckPath`, `Papers.arxiv_2203_10516.AvoidUDLSkewDyckExcursion`,
    `Papers.arxiv_2203_10516.skewDyckAvoidSeq`: finite path types and excursion enumeration sequence
    (OEIS A128729).
  - `Papers.arxiv_2203_10516.geometricSkewDyckPathEquiv`,
    `Papers.arxiv_2203_10516.countUDL_geometricSkewDyckPathEquiv`,
    `avoidGeomUDLSkewDyckPathEquiv`: UDL-preserving bijections between geometric and
    red-black skew Dyck paths.
  - `Papers.arxiv_2203_10516.PartialSkewDyckPath.length_mod_two_eq`,
    `Papers.arxiv_2203_10516.isEmpty_partialSkewDyckPath_odd_zero`,
    `Papers.arxiv_2203_10516.card_partialSkewDyckPath_odd_zero`,
    `card_avoidUDLSkewDyckPath_odd_zero`: parity invariants and odd-length excursion
    vanishing.
- **3-layer and 4-layer state automata and combinatorial recurrences**:
  - `SkewLayer3`, `classifySkewLayer3`, `SkewLayer4`,
    `Papers.arxiv_2203_10516.classifySkewLayer4`: 3-layer and 4-layer ending-state classifications.
  - `Papers.arxiv_2203_10516.skewWalkCount`, `Papers.arxiv_2203_10516.avoidSkewWalkCount`,
    `sum_skewWalkCount_layer`, `sum_avoidSkewWalkCount_layer`,
    `sum_avoidSkewWalkCount_even_zero`, `skewWalkCount_eq_zero_of_lt`:
    refined path counts and layer partition identities.
  - `skewWalkCount_succ_succ_f`, `skewWalkCount_succ_g`,
    `skewWalkCount_succ_h`, `skewWalkCount_succ_k_zero`,
    `skewWalkCount_succ_k_succ`, and `avoidSkewWalkCount_*`: exact
    combinatorial step recurrences and concrete small-`n` evaluations.

## Source correspondence

- Section 1 (`main.tex`, lines 113–200, `\label{arse4}`): geometric skew Dyck paths in `ℤ × ℤ`,
  red-black step encoding, non-self-overlapping condition, and 3-layer state graph (`SkewLayer3`,
  `classifySkewLayer3`).
- Section 1 & Section 2 (`main.tex`, lines 203–320, 407, `\label{schoas}`): 4-layer state graph
  (`SkewLayer4`, `classifySkewLayer4`), step recurrences for `up--down--left`-avoiding paths
  (`avoidSkewWalkCount_*`), parity vanishing (`card_partialSkewDyckPath_odd_zero`), and OEIS
  A128729 initial values (`skewDyckAvoidSeq_zero` through `skewDyckAvoidSeq_four`).
- Section 3 (`main.tex`, lines 472–481, 536–548): refined step recurrences tracking the number of
  contiguous `up--down--red` configurations (`skewWalkCount_*`) and initial refined counts.
-/

@[expose] public section

namespace Papers.arxiv_2203_10516

/-! ### 1. Geometric 2D skew Dyck lattice walks in `ℤ × ℤ` -/

/-- Elementary geometric step for 2D skew Dyck lattice walks in `ℤ × ℤ`:
an up-step `(1, 1)`, a down-step `(1, -1)`, or a left-step `(-1, -1)`. -/
inductive SkewDyckGeomStep : Type
  | up | down | left
  deriving DecidableEq, Repr

namespace SkewDyckGeomStep

/-- Finite enumeration of the three geometric skew Dyck steps. -/
instance instFintype : Fintype SkewDyckGeomStep where
  elems := ⟨[SkewDyckGeomStep.up, SkewDyckGeomStep.down, SkewDyckGeomStep.left], by decide⟩
  complete s := by cases s <;> simp

@[simp, grind =] theorem card : Fintype.card SkewDyckGeomStep = 3 := rfl

/-- Sum over `SkewDyckGeomStep` expanded into its three constructors. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : SkewDyckGeomStep → M) :
    ∑ s : SkewDyckGeomStep, f s = f .up + f .down + f .left := by
  rw [show (Finset.univ : Finset SkewDyckGeomStep) = {.up, .down, .left} from rfl]; simp [add_assoc]

/-- Planar displacement vector in `ℤ × ℤ` of a geometric skew Dyck step:
`.up ↦ (1, 1)`, `.down ↦ (1, -1)`, and `.left ↦ (-1, -1)`. -/
def toVec : SkewDyckGeomStep → ℤ × ℤ
  | .up => (1, 1) | .down => (1, -1) | .left => (-1, -1)

theorem toVec_def (s : SkewDyckGeomStep) :
    s.toVec = match s with | .up => (1, 1) | .down => (1, -1) | .left => (-1, -1) := by
  cases s <;> rfl

@[simp, grind =] theorem toVec_up : SkewDyckGeomStep.up.toVec = (1, 1) := rfl
@[simp, grind =] theorem toVec_down : SkewDyckGeomStep.down.toVec = (1, -1) := rfl
@[simp, grind =] theorem toVec_left : SkewDyckGeomStep.left.toVec = (-1, -1) := rfl

theorem toVec_injective : Function.Injective toVec := by
  intro a b h; cases a <;> cases b <;> simp_all

end SkewDyckGeomStep

private abbrev geomStepAct (p : ℤ × ℤ) (s : SkewDyckGeomStep) : ℤ × ℤ :=
  (p.1 + (s.toVec).1, p.2 + (s.toVec).2)

/-- Sequence of lattice vertices in `ℤ × ℤ` visited by a geometric skew Dyck walk starting at
`(0, 0)`. A walk of length `m` visits `m + 1` vertices. -/
def skewDyckVertices (w : List SkewDyckGeomStep) : List (ℤ × ℤ) :=
  w.scanl (fun p s ↦ (p.1 + (s.toVec).1, p.2 + (s.toVec).2)) (0, 0)

theorem skewDyckVertices_def (w : List SkewDyckGeomStep) :
    skewDyckVertices w = w.scanl (fun p s ↦ (p.1 + (s.toVec).1, p.2 + (s.toVec).2)) (0, 0) := rfl

/-- Endpoint in `ℤ × ℤ` reached by a geometric skew Dyck walk starting at `(0, 0)`. -/
def skewDyckEndPoint (w : List SkewDyckGeomStep) : ℤ × ℤ :=
  w.foldl (fun p s ↦ (p.1 + (s.toVec).1, p.2 + (s.toVec).2)) (0, 0)

theorem skewDyckEndPoint_def (w : List SkewDyckGeomStep) :
    skewDyckEndPoint w = w.foldl (fun p s ↦ (p.1 + (s.toVec).1, p.2 + (s.toVec).2)) (0, 0) := rfl

@[simp, grind =] theorem skewDyckVertices_nil : skewDyckVertices [] = [(0, 0)] := by
  simp [skewDyckVertices]
@[simp, grind =] theorem length_skewDyckVertices (w : List SkewDyckGeomStep) :
    (skewDyckVertices w).length = w.length + 1 := by simp [skewDyckVertices]
theorem skewDyckVertices_ne_nil (w : List SkewDyckGeomStep) : skewDyckVertices w ≠ [] := by
  simp [skewDyckVertices]
@[simp, grind =] theorem skewDyckEndPoint_nil : skewDyckEndPoint [] = (0, 0) := rfl
@[simp, grind =] theorem skewDyckEndPoint_singleton (s : SkewDyckGeomStep) :
    skewDyckEndPoint [s] = s.toVec := by cases s <;> rfl
@[simp, grind =] theorem skewDyckEndPoint_append_singleton (w : List SkewDyckGeomStep)
    (s : SkewDyckGeomStep) :
    skewDyckEndPoint (w ++ [s]) =
      ((skewDyckEndPoint w).1 + (s.toVec).1, (skewDyckEndPoint w).2 + (s.toVec).2) := by
  simp [skewDyckEndPoint]

private lemma scanl_append_singleton {α β : Type*} (f : β → α → β) (b : β) (l : List α) (a : α) :
    (l ++ [a]).scanl f b = l.scanl f b ++ [f (l.foldl f b) a] := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma getElem_scanl_eq_foldl_take {α β : Type*} (f : β → α → β) (b : β) (l : List α)
    (i : ℕ) (hi : i < (l.scanl f b).length) :
    (l.scanl f b)[i] = (l.take i).foldl f b := by
  induction l generalizing b i with
  | nil => obtain rfl : i = 0 := by simp at hi; omega
           simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.scanl_cons, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (f b x) j (by simp at hi ⊢; omega)

theorem skewDyckVertices_append_singleton (w : List SkewDyckGeomStep) (s : SkewDyckGeomStep) :
    skewDyckVertices (w ++ [s]) = skewDyckVertices w ++ [skewDyckEndPoint (w ++ [s])] := by
  simpa [skewDyckVertices, skewDyckEndPoint] using scanl_append_singleton geomStepAct (0, 0) w s

theorem getElem_skewDyckVertices (w : List SkewDyckGeomStep) (i : ℕ)
    (hi : i < (skewDyckVertices w).length) :
    (skewDyckVertices w)[i] = skewDyckEndPoint (w.take i) :=
  getElem_scanl_eq_foldl_take geomStepAct (0, 0) w i hi

/-- List of `w.length` undirected unit diagonal segments `s(p_i, p_{i+1})` in `Sym2 (ℤ × ℤ)`
traversed by the geometric walk `w`. -/
def skewDyckEdges (w : List SkewDyckGeomStep) : List (Sym2 (ℤ × ℤ)) :=
  List.zipWith (fun p q ↦ s(p, q)) (skewDyckVertices w) (skewDyckVertices w).tail

theorem skewDyckEdges_def (w : List SkewDyckGeomStep) :
    skewDyckEdges w =
      List.zipWith (fun p q ↦ s(p, q)) (skewDyckVertices w) (skewDyckVertices w).tail := rfl

@[simp, grind =] theorem skewDyckEdges_nil : skewDyckEdges [] = [] := by simp [skewDyckEdges]

@[simp, grind =] theorem length_skewDyckEdges (w : List SkewDyckGeomStep) :
    (skewDyckEdges w).length = w.length := by simp [skewDyckEdges]

@[simp, grind =] theorem getElem_skewDyckEdges (w : List SkewDyckGeomStep) (i : ℕ)
    (hi : i < (skewDyckEdges w).length) :
    (skewDyckEdges w)[i] =
      s((skewDyckVertices w)[i]'(by simp at hi ⊢; omega),
        (skewDyckVertices w)[i + 1]'(by simp at hi ⊢; omega)) := by
  simp [skewDyckEdges]

/-- Non-negativity predicate on geometric skew Dyck walks: every visited vertex `(x, y)` lies in
the upper half-plane `y ≥ 0`. -/
def IsNonNegativeGeomWalk (w : List SkewDyckGeomStep) : Prop :=
  ∀ p ∈ skewDyckVertices w, 0 ≤ p.2

theorem isNonNegativeGeomWalk_def (w : List SkewDyckGeomStep) :
    IsNonNegativeGeomWalk w ↔ ∀ p ∈ skewDyckVertices w, 0 ≤ p.2 := Iff.rfl

/-- Decidability of `IsNonNegativeGeomWalk`. -/
instance instDecidableIsNonNegativeGeomWalk (w : List SkewDyckGeomStep) :
    Decidable (IsNonNegativeGeomWalk w) :=
  inferInstanceAs (Decidable (∀ p ∈ skewDyckVertices w, 0 ≤ p.2))

@[simp] theorem isNonNegativeGeomWalk_nil : IsNonNegativeGeomWalk [] := by
  simp [IsNonNegativeGeomWalk]

/-- Combinatorial local non-backtracking condition on geometric skew Dyck walks: neither
`[.up, .left]` nor `[.left, .up]` occurs as a contiguous subword. -/
def AvoidsGeomOverlapSubword (w : List SkewDyckGeomStep) : Prop :=
  ¬ ([.up, .left] <:+: w) ∧ ¬ ([.left, .up] <:+: w)

theorem avoidsGeomOverlapSubword_def (w : List SkewDyckGeomStep) :
    AvoidsGeomOverlapSubword w ↔ ¬ ([.up, .left] <:+: w) ∧ ¬ ([.left, .up] <:+: w) := Iff.rfl

/-- Decidability of `AvoidsGeomOverlapSubword`. -/
instance instDecidableAvoidsGeomOverlapSubword (w : List SkewDyckGeomStep) :
    Decidable (AvoidsGeomOverlapSubword w) :=
  inferInstanceAs (Decidable (¬ ([.up, .left] <:+: w) ∧ ¬ ([.left, .up] <:+: w)))

@[simp] theorem avoidsGeomOverlapSubword_nil : AvoidsGeomOverlapSubword [] := by
  simp [AvoidsGeomOverlapSubword]

private lemma foldl_geomStepAct_sub (p : ℤ × ℤ) (u : List SkewDyckGeomStep) :
    (u.foldl geomStepAct p).1 - (u.foldl geomStepAct p).2 =
      (p.1 - p.2) + 2 * (u.count .down : ℤ) := by
  induction u generalizing p with
  | nil => simp
  | cons s u ih => cases s <;> simp [ih]; omega

private lemma foldl_geomStepAct_add (p : ℤ × ℤ) (u : List SkewDyckGeomStep) :
    (u.foldl geomStepAct p).1 + (u.foldl geomStepAct p).2 =
      (p.1 + p.2) + 2 * (u.count .up : ℤ) - 2 * (u.count .left : ℤ) := by
  induction u generalizing p with
  | nil => simp
  | cons s u ih => cases s <;> (simp [ih]; omega)

private lemma count_geomStep_sum (u : List SkewDyckGeomStep) :
    u.count .up + u.count .down + u.count .left = u.length := by
  induction u with
  | nil => simp
  | cons s u ih => cases s <;> (simp; omega)

private lemma infix_overlap_of_mem_up_left {u : List SkewDyckGeomStep}
    (hd : SkewDyckGeomStep.down ∉ u) (hu : SkewDyckGeomStep.up ∈ u)
    (hl : SkewDyckGeomStep.left ∈ u) :
    [.up, .left] <:+: u ∨ [.left, .up] <:+: u := by
  induction u with
  | nil => simp at hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hu hl
      exact absurd (hu.trans hl.symm) (by decide)
    | cons b tail =>
      have ha_ne : a ≠ .down := fun h ↦ hd (by simp [h])
      have hb_ne : b ≠ .down := fun h ↦ hd (by simp [h])
      have hd_rest : SkewDyckGeomStep.down ∉ b :: tail := fun h ↦ hd (List.mem_cons_of_mem a h)
      by_cases hab : a = b
      · subst hab
        have hu' : SkewDyckGeomStep.up ∈ a :: tail := by
          rcases List.mem_cons.mp hu with rfl | h <;> [exact List.mem_cons_self; exact h]
        have hl' : SkewDyckGeomStep.left ∈ a :: tail := by
          rcases List.mem_cons.mp hl with rfl | h <;> [exact List.mem_cons_self; exact h]
        rcases ih hd_rest hu' hl' with h1 | h2
        · exact Or.inl (h1.trans (List.infix_cons_iff.mpr (Or.inr List.infix_rfl)))
        · exact Or.inr (h2.trans (List.infix_cons_iff.mpr (Or.inr List.infix_rfl)))
      · cases a <;> cases b <;>
          first | exact absurd rfl hab | exact absurd rfl ha_ne | exact absurd rfl hb_ne
                | exact Or.inl ⟨[], tail, rfl⟩ | exact Or.inr ⟨[], tail, rfl⟩

private lemma nodup_skewDyckVertices_of_avoidsGeomOverlapSubword {w : List SkewDyckGeomStep}
    (hw : AvoidsGeomOverlapSubword w) : (skewDyckVertices w).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj h_eq
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, Option.some.injEq,
    getElem_skewDyckVertices w i (by omega), getElem_skewDyckVertices w j hj] at h_eq
  have hlen_w : j ≤ w.length := by simp at hj; omega
  let u := (w.drop i).take (j - i)
  have htake : w.take j = w.take i ++ u := by
    have h1 : w.take j = (w.take j).take i ++ (w.take j).drop i := (List.take_append_drop i _).symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1
    exact h1
  have hfold : u.foldl geomStepAct (skewDyckEndPoint (w.take i)) = skewDyckEndPoint (w.take i) := by
    simpa [skewDyckEndPoint, htake, List.foldl_append] using h_eq.symm
  have hsub := foldl_geomStepAct_sub (skewDyckEndPoint (w.take i)) u
  have hadd := foldl_geomStepAct_add (skewDyckEndPoint (w.take i)) u
  rw [hfold] at hsub hadd
  have hcd : u.count .down = 0 := by omega
  have hcul : u.count .up = u.count .left := by omega
  have hulen : u.length = j - i := by simp [u, List.length_take, List.length_drop]; omega
  have hsum := count_geomStep_sum u
  have hu_infix : u <:+: w :=
    (List.take_prefix (j - i) (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix
  rcases infix_overlap_of_mem_up_left (List.count_eq_zero.mp hcd)
      (List.count_pos_iff.mp (by omega)) (List.count_pos_iff.mp (by omega)) with h1 | h2
  · exact hw.1 (h1.trans hu_infix)
  · exact hw.2 (h2.trans hu_infix)

private lemma nodup_skewDyckEdges_of_nodup_skewDyckVertices {w : List SkewDyckGeomStep}
    (hv : (skewDyckVertices w).Nodup) : (skewDyckEdges w).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?] at hv ⊢
  intro i j hij hj h_eq
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, Option.some.injEq,
    getElem_skewDyckEdges w i (by omega), getElem_skewDyckEdges w j hj, Sym2.eq_iff] at h_eq
  have hlen : j < w.length := by simpa using hj
  rcases h_eq with ⟨h1, _⟩ | ⟨h1, _⟩
  · refine hv i j hij (by simp; omega) ?_
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    exact congrArg some h1
  · refine hv i (j + 1) (by omega) (by simp; omega) ?_
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    exact congrArg some h1

private lemma not_nodup_skewDyckEdges_of_infix_cancel {w : List SkewDyckGeomStep}
    {s₁ s₂ : SkewDyckGeomStep} (hc : s₁.toVec.1 + s₂.toVec.1 = 0 ∧ s₁.toVec.2 + s₂.toVec.2 = 0)
    (hinf : [s₁, s₂] <:+: w) : ¬ (skewDyckEdges w).Nodup := by
  rcases hinf with ⟨l₁, l₂, rfl⟩
  rw [List.nodup_iff_getElem?_ne_getElem?]
  push Not
  have hlen : l₁.length + 1 < (skewDyckEdges (l₁ ++ [s₁, s₂] ++ l₂)).length := by simp
  refine ⟨l₁.length, l₁.length + 1, by omega, hlen, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlen, Option.some.injEq,
    getElem_skewDyckEdges _ l₁.length (by omega), getElem_skewDyckEdges _ (l₁.length + 1) hlen]
  have ht0 : (l₁ ++ [s₁, s₂] ++ l₂).take l₁.length = l₁ := by rw [List.append_assoc, List.take_left]
  have ht1 : (l₁ ++ [s₁, s₂] ++ l₂).take (l₁.length + 1) = l₁ ++ [s₁] := by
    rw [show l₁ ++ [s₁, s₂] ++ l₂ = (l₁ ++ [s₁]) ++ ([s₂] ++ l₂) by simp,
      ← List.length_singleton (a := s₁), ← List.length_append, List.take_left]
  have ht2 : (l₁ ++ [s₁, s₂] ++ l₂).take (l₁.length + 1 + 1) = l₁ ++ [s₁, s₂] := by
    rw [show l₁.length + 1 + 1 = (l₁ ++ [s₁, s₂]).length by simp, List.take_left]
  rw [getElem_skewDyckVertices _ l₁.length (by simp at hlen ⊢; omega),
    getElem_skewDyckVertices _ (l₁.length + 1) (by simp),
    getElem_skewDyckVertices _ (l₁.length + 1 + 1) (by simp), ht0, ht1, ht2]
  have hp2 : skewDyckEndPoint (l₁ ++ [s₁, s₂]) = skewDyckEndPoint l₁ := by
    rw [show l₁ ++ [s₁, s₂] = (l₁ ++ [s₁]) ++ [s₂] by simp,
      skewDyckEndPoint_append_singleton, skewDyckEndPoint_append_singleton]
    ext <;> simp <;> omega
  rw [hp2]
  exact Sym2.eq_swap

private lemma avoidsGeomOverlapSubword_of_nodup_skewDyckEdges {w : List SkewDyckGeomStep}
    (he : (skewDyckEdges w).Nodup) : AvoidsGeomOverlapSubword w :=
  ⟨fun h ↦ not_nodup_skewDyckEdges_of_infix_cancel ⟨by decide, by decide⟩ h he,
   fun h ↦ not_nodup_skewDyckEdges_of_infix_cancel ⟨by decide, by decide⟩ h he⟩

/-- Geometric non-self-overlapping characterization (vertex form): a geometric skew Dyck walk
traverses no undirected unit diagonal segment twice if and only if it visits no lattice vertex
twice. -/
theorem nodup_skewDyckEdges_iff_nodup_skewDyckVertices (w : List SkewDyckGeomStep) :
    (skewDyckEdges w).Nodup ↔ (skewDyckVertices w).Nodup :=
  ⟨fun he ↦ nodup_skewDyckVertices_of_avoidsGeomOverlapSubword
      (avoidsGeomOverlapSubword_of_nodup_skewDyckEdges he),
   nodup_skewDyckEdges_of_nodup_skewDyckVertices⟩

/-- Geometric non-self-overlapping characterization (combinatorial subword form): a geometric skew
Dyck walk traverses no undirected unit diagonal segment twice if and only if it avoids the
contiguous subwords `[.up, .left]` and `[.left, .up]`. -/
theorem nodup_skewDyckEdges_iff_avoidsGeomOverlapSubword (w : List SkewDyckGeomStep) :
    (skewDyckEdges w).Nodup ↔ AvoidsGeomOverlapSubword w :=
  ⟨avoidsGeomOverlapSubword_of_nodup_skewDyckEdges,
   fun hw ↦ nodup_skewDyckEdges_of_nodup_skewDyckVertices
      (nodup_skewDyckVertices_of_avoidsGeomOverlapSubword hw)⟩

/-- A geometric skew Dyck walk visits no lattice vertex twice if and only if it avoids contiguous
`[.up, .left]` and `[.left, .up]` subwords. -/
theorem nodup_skewDyckVertices_iff_avoidsGeomOverlapSubword (w : List SkewDyckGeomStep) :
    (skewDyckVertices w).Nodup ↔ AvoidsGeomOverlapSubword w :=
  (nodup_skewDyckEdges_iff_nodup_skewDyckVertices w).symm.trans
    (nodup_skewDyckEdges_iff_avoidsGeomOverlapSubword w)

/-- Number of contiguous occurrences of `[.up, .down, .left]` in a geometric skew Dyck walk `w`. -/
def countGeomUDL : List SkewDyckGeomStep → ℕ
  | [] => 0
  | s :: rest => (if [.up, .down, .left] <+: s :: rest then 1 else 0) + countGeomUDL rest

theorem countGeomUDL_def (w : List SkewDyckGeomStep) :
    countGeomUDL w =
      match w with
      | [] => 0
      | s :: rest => (if [.up, .down, .left] <+: s :: rest then 1 else 0) + countGeomUDL rest := by
  cases w <;> rfl

@[simp, grind =] theorem countGeomUDL_nil : countGeomUDL [] = 0 := rfl
@[simp, grind =] theorem countGeomUDL_singleton (s : SkewDyckGeomStep) : countGeomUDL [s] = 0 := by
  simp [countGeomUDL]

theorem countGeomUDL_cons (s : SkewDyckGeomStep) (rest : List SkewDyckGeomStep) :
    countGeomUDL (s :: rest) =
      (if [.up, .down, .left] <+: s :: rest then 1 else 0) + countGeomUDL rest := rfl

/-- Predicate asserting that a geometric walk avoids contiguous `[.up, .down, .left]` subwords. -/
def AvoidsGeomUDL (w : List SkewDyckGeomStep) : Prop :=
  ¬ ([.up, .down, .left] <:+: w)

theorem avoidsGeomUDL_def (w : List SkewDyckGeomStep) :
    AvoidsGeomUDL w ↔ ¬ ([.up, .down, .left] <:+: w) := Iff.rfl

/-- Decidability of `AvoidsGeomUDL`. -/
instance instDecidableAvoidsGeomUDL (w : List SkewDyckGeomStep) :
    Decidable (AvoidsGeomUDL w) :=
  inferInstanceAs (Decidable (¬ ([.up, .down, .left] <:+: w)))

/-- A geometric walk avoids contiguous `[.up, .down, .left]` subwords if and only if its count of
`[.up, .down, .left]` occurrences is zero. -/
@[simp, grind =]
theorem avoidsGeomUDL_iff_countGeomUDL_eq_zero (w : List SkewDyckGeomStep) :
    AvoidsGeomUDL w ↔ countGeomUDL w = 0 := by
  induction w with
  | nil => simp [AvoidsGeomUDL]
  | cons s rest ih =>
    simp only [AvoidsGeomUDL, List.infix_cons_iff, not_or, countGeomUDL_cons, Nat.add_eq_zero_iff,
      ite_eq_right_iff, one_ne_zero, imp_false]
    exact and_congr_right' ih

/-- A geometric 2D skew Dyck path of length `m` ending at height `k`: a non-negative,
non-self-overlapping walk in `ℤ × ℤ` starting at `(0, 0)` of `m` steps with final ordinate `k`. -/
abbrev GeometricSkewDyckPath (m k : ℕ) : Type :=
  { w : List SkewDyckGeomStep //
      IsNonNegativeGeomWalk w ∧ (skewDyckEdges w).Nodup ∧
        w.length = m ∧ (skewDyckEndPoint w).2 = (k : ℤ) }

namespace GeometricSkewDyckPath

/-- Finite enumeration of `GeometricSkewDyckPath m k`. -/
instance instFintype (m k : ℕ) : Fintype (GeometricSkewDyckPath m k) :=
  Fintype.ofEquiv
    { f : Fin m → SkewDyckGeomStep //
        IsNonNegativeGeomWalk (List.ofFn f) ∧ (skewDyckEdges (List.ofFn f)).Nodup ∧
          (skewDyckEndPoint (List.ofFn f)).2 = (k : ℤ) }
    { toFun := fun f ↦ ⟨List.ofFn f.1, f.2.1, f.2.2.1, List.length_ofFn, f.2.2.2⟩
      invFun := fun w ↦
        ⟨fun i ↦ w.1[i.1]'(by have := w.2.2.2.1; omega), by
          have hw : List.ofFn (fun i : Fin m ↦ w.1[i.1]'(by have := w.2.2.2.1; omega)) = w.1 := by
            rcases w with ⟨l, _, _, rfl, _⟩; exact List.ofFn_getElem
          rw [hw]; exact ⟨w.2.1, w.2.2.1, w.2.2.2.2⟩⟩
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun w ↦
        Subtype.ext (by rcases w with ⟨l, _, _, rfl, _⟩; exact List.ofFn_getElem) }

end GeometricSkewDyckPath

/-! ### 2. Red-black Dyck step model, exact bijection, and parity -/

/-- Red-black Dyck step alphabet encoding skew Dyck paths: an up-step `(1, 1)`, a black down-step
`(1, -1)`, or a red down-step `(1, -1)` (representing a geometric left-step `(-1, -1)`). -/
inductive SkewDyckStep : Type
  | up | downBlack | downRed
  deriving DecidableEq, Repr

namespace SkewDyckStep

/-- Finite enumeration of the three red-black skew Dyck steps. -/
instance instFintype : Fintype SkewDyckStep where
  elems := ⟨[SkewDyckStep.up, SkewDyckStep.downBlack, SkewDyckStep.downRed], by decide⟩
  complete s := by cases s <;> simp

@[simp, grind =] theorem card : Fintype.card SkewDyckStep = 3 := rfl

/-- Sum over `SkewDyckStep` expanded into its three constructors. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : SkewDyckStep → M) :
    ∑ s : SkewDyckStep, f s = f .up + f .downBlack + f .downRed := by
  rw [show (Finset.univ : Finset SkewDyckStep) = {.up, .downBlack, .downRed} from rfl]
  simp [add_assoc]

end SkewDyckStep

/-- Bijection between geometric skew Dyck steps and red-black Dyck steps replacing `.left` by
`.downRed`. -/
def skewDyckGeomEquivStep : SkewDyckGeomStep ≃ SkewDyckStep where
  toFun | .up => .up | .down => .downBlack | .left => .downRed
  invFun | .up => .up | .downBlack => .down | .downRed => .left
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] theorem skewDyckGeomEquivStep_up : skewDyckGeomEquivStep .up = .up := rfl
@[simp, grind =] theorem skewDyckGeomEquivStep_down :
    skewDyckGeomEquivStep .down = .downBlack := rfl
@[simp, grind =] theorem skewDyckGeomEquivStep_left :
    skewDyckGeomEquivStep .left = .downRed := rfl
@[simp, grind =] theorem skewDyckGeomEquivStep_symm_up :
    skewDyckGeomEquivStep.symm .up = .up := rfl
@[simp, grind =] theorem skewDyckGeomEquivStep_symm_downBlack :
    skewDyckGeomEquivStep.symm .downBlack = .down := rfl
@[simp, grind =] theorem skewDyckGeomEquivStep_symm_downRed :
    skewDyckGeomEquivStep.symm .downRed = .left := rfl

/-- Vertical height increment (`+1`, `-1`, `-1`) of a red-black skew Dyck step. -/
def skewStepDelta : SkewDyckStep → ℤ
  | .up => 1 | .downBlack => -1 | .downRed => -1

theorem skewStepDelta_def (s : SkewDyckStep) :
    skewStepDelta s = match s with | .up => 1 | .downBlack => -1 | .downRed => -1 := by
  cases s <;> rfl

@[simp, grind =] theorem skewStepDelta_up : skewStepDelta .up = 1 := rfl
@[simp, grind =] theorem skewStepDelta_downBlack : skewStepDelta .downBlack = -1 := rfl
@[simp, grind =] theorem skewStepDelta_downRed : skewStepDelta .downRed = -1 := rfl
@[simp, grind =] theorem skewStepDelta_skewDyckGeomEquivStep (s : SkewDyckGeomStep) :
    skewStepDelta (skewDyckGeomEquivStep s) = (s.toVec).2 := by cases s <;> rfl
@[simp, grind =] theorem toVec_snd_skewDyckGeomEquivStep_symm (s : SkewDyckStep) :
    ((skewDyckGeomEquivStep.symm s).toVec).2 = skewStepDelta s := by cases s <;> rfl

/-- Sequence of vertical heights visited by a word in `SkewDyckStep` starting at height `0`. -/
def skewHeights (w : List SkewDyckStep) : List ℤ :=
  w.scanl (fun h s ↦ h + skewStepDelta s) 0

theorem skewHeights_def (w : List SkewDyckStep) :
    skewHeights w = w.scanl (fun h s ↦ h + skewStepDelta s) 0 := rfl

/-- Ending height reached by a word in `SkewDyckStep` starting at height `0`. -/
def skewEndHeight (w : List SkewDyckStep) : ℤ :=
  w.foldl (fun h s ↦ h + skewStepDelta s) 0

theorem skewEndHeight_def (w : List SkewDyckStep) :
    skewEndHeight w = w.foldl (fun h s ↦ h + skewStepDelta s) 0 := rfl

@[simp, grind =] theorem skewHeights_nil : skewHeights [] = [0] := by simp [skewHeights]
@[simp, grind =] theorem length_skewHeights (w : List SkewDyckStep) :
    (skewHeights w).length = w.length + 1 := by simp [skewHeights]
@[simp, grind =] theorem skewEndHeight_nil : skewEndHeight [] = 0 := rfl
@[simp, grind =] theorem skewEndHeight_singleton (s : SkewDyckStep) :
    skewEndHeight [s] = skewStepDelta s := by simp [skewEndHeight]
@[grind =] theorem skewEndHeight_append_singleton (w : List SkewDyckStep)
    (s : SkewDyckStep) : skewEndHeight (w ++ [s]) = skewEndHeight w + skewStepDelta s := by
  simp [skewEndHeight]

theorem skewHeights_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    skewHeights (w ++ [s]) = skewHeights w ++ [skewEndHeight (w ++ [s])] := by
  simpa [skewHeights, skewEndHeight] using
    scanl_append_singleton (fun h s ↦ h + skewStepDelta s) 0 w s

theorem skewEndHeight_mem_skewHeights (w : List SkewDyckStep) :
    skewEndHeight w ∈ skewHeights w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s _ => rw [skewHeights_append_singleton]; simp

private lemma foldl_skewStepDelta_eq_add (h₀ : ℤ) (w : List SkewDyckStep) :
    w.foldl (fun h s ↦ h + skewStepDelta s) h₀ = h₀ + skewEndHeight w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
      simp [List.foldl_append, ih, skewEndHeight_append_singleton, add_assoc]

@[simp, grind =] theorem skewEndHeight_append (w₁ w₂ : List SkewDyckStep) :
    skewEndHeight (w₁ ++ w₂) = skewEndHeight w₁ + skewEndHeight w₂ := by
  simpa [skewEndHeight] using foldl_skewStepDelta_eq_add (skewEndHeight w₁) w₂

private lemma scanl_map_geomEquiv_snd (p : ℤ × ℤ) (w : List SkewDyckGeomStep) :
    (w.map skewDyckGeomEquivStep).scanl (fun h s ↦ h + skewStepDelta s) p.2 =
      (w.scanl geomStepAct p).map Prod.snd := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih =>
    simp only [List.map_cons, List.scanl_cons, skewStepDelta_skewDyckGeomEquivStep]
    exact congrArg (p.2 :: ·) (ih (geomStepAct p s))

private lemma foldl_map_geomEquiv_snd (p : ℤ × ℤ) (w : List SkewDyckGeomStep) :
    (w.map skewDyckGeomEquivStep).foldl (fun h s ↦ h + skewStepDelta s) p.2 =
      (w.foldl geomStepAct p).2 := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih =>
    simp only [List.map_cons, List.foldl_cons, skewStepDelta_skewDyckGeomEquivStep]
    exact ih (geomStepAct p s)

@[simp, grind =] theorem skewHeights_map_skewDyckGeomEquivStep (w : List SkewDyckGeomStep) :
    skewHeights (w.map skewDyckGeomEquivStep) = (skewDyckVertices w).map Prod.snd :=
  scanl_map_geomEquiv_snd (0, 0) w
@[simp, grind =] theorem skewEndHeight_map_skewDyckGeomEquivStep (w : List SkewDyckGeomStep) :
    skewEndHeight (w.map skewDyckGeomEquivStep) = (skewDyckEndPoint w).2 :=
  foldl_map_geomEquiv_snd (0, 0) w

/-- Forbidden-overlap predicate in the red-black model: neither `[.up, .downRed]` nor
`[.downRed, .up]` occurs as a contiguous subword. -/
def AvoidsOverlapPair (w : List SkewDyckStep) : Prop :=
  ¬ ([.up, .downRed] <:+: w) ∧ ¬ ([.downRed, .up] <:+: w)

theorem avoidsOverlapPair_def (w : List SkewDyckStep) :
    AvoidsOverlapPair w ↔ ¬ ([.up, .downRed] <:+: w) ∧ ¬ ([.downRed, .up] <:+: w) := Iff.rfl

/-- Decidability of `AvoidsOverlapPair`. -/
instance instDecidableAvoidsOverlapPair (w : List SkewDyckStep) :
    Decidable (AvoidsOverlapPair w) :=
  inferInstanceAs (Decidable (¬ ([.up, .downRed] <:+: w) ∧ ¬ ([.downRed, .up] <:+: w)))

@[simp] theorem avoidsOverlapPair_nil : AvoidsOverlapPair [] := by simp [AvoidsOverlapPair]

private lemma infix_map_equiv_iff {α β : Type*} (e : α ≃ β) (u w : List α) :
    u.map e <:+: w.map e ↔ u <:+: w :=
  ⟨fun ⟨l₁, l₂, h⟩ ↦ ⟨l₁.map e.symm, l₂.map e.symm, by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map e.symm) h⟩,
   fun h ↦ h.map e⟩

private lemma prefix_map_equiv_iff {α β : Type*} (e : α ≃ β) (u w : List α) :
    u.map e <+: w.map e ↔ u <+: w :=
  ⟨fun ⟨l, h⟩ ↦ ⟨l.map e.symm, by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map e.symm) h⟩,
   fun h ↦ h.map e⟩

@[simp, grind =] theorem avoidsOverlapPair_map_skewDyckGeomEquivStep (w : List SkewDyckGeomStep) :
    AvoidsOverlapPair (w.map skewDyckGeomEquivStep) ↔ AvoidsGeomOverlapSubword w := by
  have h1 : ([.up, .downRed] : List SkewDyckStep) = [.up, .left].map skewDyckGeomEquivStep := rfl
  have h2 : ([.downRed, .up] : List SkewDyckStep) = [.left, .up].map skewDyckGeomEquivStep := rfl
  rw [AvoidsOverlapPair, AvoidsGeomOverlapSubword, h1, h2,
    infix_map_equiv_iff skewDyckGeomEquivStep, infix_map_equiv_iff skewDyckGeomEquivStep]

/-- Validity predicate for red-black skew Dyck words: all intermediate heights are non-negative and
contiguous `[.up, .downRed]` and `[.downRed, .up]` pairs are avoided. -/
def IsValidSkewDyckWord (w : List SkewDyckStep) : Prop :=
  (∀ h ∈ skewHeights w, 0 ≤ h) ∧ AvoidsOverlapPair w

theorem isValidSkewDyckWord_def (w : List SkewDyckStep) :
    IsValidSkewDyckWord w ↔ (∀ h ∈ skewHeights w, 0 ≤ h) ∧ AvoidsOverlapPair w := Iff.rfl

/-- Decidability of `IsValidSkewDyckWord`. -/
instance instDecidableIsValidSkewDyckWord (w : List SkewDyckStep) :
    Decidable (IsValidSkewDyckWord w) :=
  inferInstanceAs (Decidable ((∀ h ∈ skewHeights w, 0 ≤ h) ∧ AvoidsOverlapPair w))

@[simp] theorem isValidSkewDyckWord_nil : IsValidSkewDyckWord [] := by simp [IsValidSkewDyckWord]

@[simp, grind =] theorem isValidSkewDyckWord_map_skewDyckGeomEquivStep (w : List SkewDyckGeomStep) :
    IsValidSkewDyckWord (w.map skewDyckGeomEquivStep) ↔
      IsNonNegativeGeomWalk w ∧ (skewDyckEdges w).Nodup := by
  rw [IsValidSkewDyckWord, skewHeights_map_skewDyckGeomEquivStep, List.forall_mem_map,
    avoidsOverlapPair_map_skewDyckGeomEquivStep, nodup_skewDyckEdges_iff_avoidsGeomOverlapSubword,
    IsNonNegativeGeomWalk]

/-- Number of contiguous occurrences of `[.up, .downBlack, .downRed]` (`up--down--red`) in a
red-black skew Dyck word `w`. -/
def countUDL : List SkewDyckStep → ℕ
  | [] => 0
  | s :: rest => (if [.up, .downBlack, .downRed] <+: s :: rest then 1 else 0) + countUDL rest

theorem countUDL_def (w : List SkewDyckStep) :
    countUDL w =
      match w with
      | [] => 0
      | s :: rest =>
        (if [.up, .downBlack, .downRed] <+: s :: rest then 1 else 0) + countUDL rest := by
  cases w <;> rfl

@[simp, grind =] theorem countUDL_nil : countUDL [] = 0 := rfl
@[simp, grind =] theorem countUDL_singleton (s : SkewDyckStep) : countUDL [s] = 0 := by
  simp [countUDL]

theorem countUDL_cons (s : SkewDyckStep) (rest : List SkewDyckStep) :
    countUDL (s :: rest) =
      (if [.up, .downBlack, .downRed] <+: s :: rest then 1 else 0) + countUDL rest := rfl

@[simp, grind =] theorem countUDL_map_skewDyckGeomEquivStep (w : List SkewDyckGeomStep) :
    countUDL (w.map skewDyckGeomEquivStep) = countGeomUDL w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    have hp : ([.up, .downBlack, .downRed] <+: (s :: rest).map skewDyckGeomEquivStep) ↔
        ([.up, .down, .left] <+: s :: rest) :=
      prefix_map_equiv_iff skewDyckGeomEquivStep [.up, .down, .left] (s :: rest)
    simp only [List.map_cons] at hp ⊢
    simp only [countUDL_cons, countGeomUDL_cons, ih, hp]

/-- Predicate asserting that a red-black skew Dyck word avoids contiguous
`[.up, .downBlack, .downRed]` (`up--down--red`) subwords. -/
def AvoidsUDL (w : List SkewDyckStep) : Prop :=
  ¬ ([.up, .downBlack, .downRed] <:+: w)

theorem avoidsUDL_def (w : List SkewDyckStep) :
    AvoidsUDL w ↔ ¬ ([.up, .downBlack, .downRed] <:+: w) := Iff.rfl

/-- Decidability of `AvoidsUDL`. -/
instance instDecidableAvoidsUDL (w : List SkewDyckStep) : Decidable (AvoidsUDL w) :=
  inferInstanceAs (Decidable (¬ ([.up, .downBlack, .downRed] <:+: w)))

/-- A red-black skew Dyck word avoids contiguous `[.up, .downBlack, .downRed]` subwords if and only
if its `countUDL` statistic vanishes. -/
@[simp, grind =]
theorem avoidsUDL_iff_countUDL_eq_zero (w : List SkewDyckStep) :
    AvoidsUDL w ↔ countUDL w = 0 := by
  induction w with
  | nil => simp [AvoidsUDL]
  | cons s rest ih =>
    simp only [AvoidsUDL, List.infix_cons_iff, not_or, countUDL_cons, Nat.add_eq_zero_iff,
      ite_eq_right_iff, one_ne_zero, imp_false]
    exact and_congr_right' ih

/-- Partial skew Dyck path in the red-black model of length `m` ending at height `k`. -/
abbrev PartialSkewDyckPath (m k : ℕ) : Type :=
  { w : List SkewDyckStep // IsValidSkewDyckWord w ∧ w.length = m ∧ skewEndHeight w = (k : ℤ) }

namespace PartialSkewDyckPath

/-- Finite enumeration of `PartialSkewDyckPath m k`. -/
instance instFintype (m k : ℕ) : Fintype (PartialSkewDyckPath m k) :=
  Fintype.ofEquiv
    { f : Fin m → SkewDyckStep //
        IsValidSkewDyckWord (List.ofFn f) ∧ skewEndHeight (List.ofFn f) = (k : ℤ) }
    { toFun := fun f ↦ ⟨List.ofFn f.1, f.2.1, List.length_ofFn, f.2.2⟩
      invFun := fun w ↦
        ⟨fun i ↦ w.1[i.1]'(by have := w.2.2.1; omega), by
          have hw : List.ofFn (fun i : Fin m ↦ w.1[i.1]'(by have := w.2.2.1; omega)) = w.1 := by
            rcases w with ⟨l, _, rfl, _⟩; exact List.ofFn_getElem
          rw [hw]; exact ⟨w.2.1, w.2.2.2⟩⟩
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun w ↦ Subtype.ext (by rcases w with ⟨l, _, rfl, _⟩; exact List.ofFn_getElem) }

theorem isValidSkewDyckWord {m k : ℕ} (p : PartialSkewDyckPath m k) : IsValidSkewDyckWord p.1 :=
  p.2.1

@[simp, grind =] theorem length_val {m k : ℕ} (p : PartialSkewDyckPath m k) : p.1.length = m :=
  p.2.2.1

@[simp, grind =] theorem skewEndHeight_val {m k : ℕ} (p : PartialSkewDyckPath m k) :
    skewEndHeight p.1 = (k : ℤ) := p.2.2.2

end PartialSkewDyckPath

/-- Partial skew Dyck path of length `m` ending at height `k` avoiding contiguous
`[.up, .downBlack, .downRed]` subwords. -/
abbrev AvoidUDLSkewDyckPath (m k : ℕ) : Type :=
  { p : PartialSkewDyckPath m k // AvoidsUDL p.1 }

/-- Full skew Dyck excursion of semilength `n` (length `2 * n`, returning to level `0`). -/
abbrev SkewDyckPath (n : ℕ) : Type := PartialSkewDyckPath (2 * n) 0

/-- Skew Dyck excursion of semilength `n` avoiding contiguous `up--down--left`
(`[.up, .downBlack, .downRed]`) subwords. -/
abbrev AvoidUDLSkewDyckExcursion (n : ℕ) : Type := AvoidUDLSkewDyckPath (2 * n) 0

/-- Number of skew Dyck excursions of semilength `n` avoiding contiguous `up--down--left` subwords
(OEIS A128729). -/
def skewDyckAvoidSeq (n : ℕ) : ℕ :=
  Fintype.card (AvoidUDLSkewDyckExcursion n)

theorem skewDyckAvoidSeq_def (n : ℕ) :
    skewDyckAvoidSeq n = Fintype.card (AvoidUDLSkewDyckExcursion n) := rfl

/-- Exact bijection between geometric 2D skew Dyck paths of length `m` ending at height `k` and
red-black partial skew Dyck paths of length `m` ending at height `k`. -/
def geometricSkewDyckPathEquiv (m k : ℕ) :
    GeometricSkewDyckPath m k ≃ PartialSkewDyckPath m k where
  toFun p :=
    ⟨p.1.map skewDyckGeomEquivStep,
      (isValidSkewDyckWord_map_skewDyckGeomEquivStep p.1).mpr ⟨p.2.1, p.2.2.1⟩,
      by simp [p.2.2.2.1], by simp [p.2.2.2.2]⟩
  invFun q :=
    ⟨q.1.map skewDyckGeomEquivStep.symm, by
      have hmap : (q.1.map skewDyckGeomEquivStep.symm).map skewDyckGeomEquivStep = q.1 := by
        simp [List.map_map, Function.comp_def]
      have hval : IsNonNegativeGeomWalk (q.1.map skewDyckGeomEquivStep.symm) ∧
          (skewDyckEdges (q.1.map skewDyckGeomEquivStep.symm)).Nodup := by
        rw [← isValidSkewDyckWord_map_skewDyckGeomEquivStep, hmap]; exact q.2.1
      have hend : (skewDyckEndPoint (q.1.map skewDyckGeomEquivStep.symm)).2 = (k : ℤ) := by
        rw [← skewEndHeight_map_skewDyckGeomEquivStep, hmap]; exact q.2.2.2
      exact ⟨hval.1, hval.2, by simp, hend⟩⟩
  left_inv p := Subtype.ext (by simp [List.map_map, Function.comp_def])
  right_inv q := Subtype.ext (by simp [List.map_map, Function.comp_def])

@[simp, grind =] theorem geometricSkewDyckPathEquiv_val (m k : ℕ) (p : GeometricSkewDyckPath m k) :
    (geometricSkewDyckPathEquiv m k p).1 = p.1.map skewDyckGeomEquivStep := rfl

@[simp, grind =] theorem geometricSkewDyckPathEquiv_symm_val (m k : ℕ)
    (q : PartialSkewDyckPath m k) :
    ((geometricSkewDyckPathEquiv m k).symm q).1 = q.1.map skewDyckGeomEquivStep.symm := rfl

/-- The bijection `geometricSkewDyckPathEquiv` preserves the number of contiguous `up--down--left`
(`up--down--red`) subwords. -/
@[grind =]
theorem countUDL_geometricSkewDyckPathEquiv (m k : ℕ) (p : GeometricSkewDyckPath m k) :
    countUDL ((geometricSkewDyckPathEquiv m k p).1) = countGeomUDL p.1 :=
  countUDL_map_skewDyckGeomEquivStep p.1

/-- Induced bijection between geometric skew Dyck paths avoiding `[.up, .down, .left]` and
red-black skew Dyck paths avoiding `[.up, .downBlack, .downRed]`. -/
def avoidGeomUDLSkewDyckPathEquiv (m k : ℕ) :
    { p : GeometricSkewDyckPath m k // AvoidsGeomUDL p.1 } ≃ AvoidUDLSkewDyckPath m k where
  toFun p :=
    ⟨geometricSkewDyckPathEquiv m k p.1, by
      simpa [avoidsUDL_iff_countUDL_eq_zero] using
        (avoidsGeomUDL_iff_countGeomUDL_eq_zero p.1.1).mp p.2⟩
  invFun q :=
    ⟨(geometricSkewDyckPathEquiv m k).symm q.1, by
      have hq := (avoidsUDL_iff_countUDL_eq_zero q.1.1).mp q.2
      have hrev := countUDL_geometricSkewDyckPathEquiv m k
        ((geometricSkewDyckPathEquiv m k).symm q.1)
      rw [Equiv.apply_symm_apply] at hrev
      exact (avoidsGeomUDL_iff_countGeomUDL_eq_zero _).mpr (hrev.symm.trans hq)⟩
  left_inv p := Subtype.ext ((geometricSkewDyckPathEquiv m k).left_inv p.1)
  right_inv q := Subtype.ext ((geometricSkewDyckPathEquiv m k).right_inv q.1)

@[simp, grind =] theorem avoidGeomUDLSkewDyckPathEquiv_val (m k : ℕ)
    (p : { p : GeometricSkewDyckPath m k // AvoidsGeomUDL p.1 }) :
    (avoidGeomUDLSkewDyckPathEquiv m k p).1 = geometricSkewDyckPathEquiv m k p.1 := rfl

@[simp, grind =] theorem avoidGeomUDLSkewDyckPathEquiv_symm_val (m k : ℕ)
    (q : AvoidUDLSkewDyckPath m k) :
    ((avoidGeomUDLSkewDyckPathEquiv m k).symm q).1 =
      (geometricSkewDyckPathEquiv m k).symm q.1 := rfl

private lemma skewEndHeight_le_length (w : List SkewDyckStep) :
    skewEndHeight w ≤ (w.length : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    rw [skewEndHeight_append_singleton, List.length_append, List.length_singleton]
    cases s <;> simp at ih ⊢ <;> omega

private lemma length_sub_skewEndHeight_even (w : List SkewDyckStep) :
    ∃ d : ℤ, (w.length : ℤ) - skewEndHeight w = 2 * d := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, by simp⟩
  | append_singleton w s ih =>
    rcases ih with ⟨d, hd⟩
    rw [skewEndHeight_append_singleton, List.length_append, List.length_singleton]
    cases s <;> [exact ⟨d, by simp; omega⟩; exact ⟨d + 1, by simp; omega⟩;
      exact ⟨d + 1, by simp; omega⟩]

/-- The ending height `k` of a partial skew Dyck path of length `m` never exceeds `m`. -/
theorem PartialSkewDyckPath.le_length {m k : ℕ} (p : PartialSkewDyckPath m k) : k ≤ m := by
  have h := skewEndHeight_le_length p.1; rw [p.skewEndHeight_val, p.length_val] at h; omega

/-- Parity invariant for partial skew Dyck paths: the walk length `m` and ending height `k` have
the same parity modulo `2`. -/
theorem PartialSkewDyckPath.length_mod_two_eq {m k : ℕ} (p : PartialSkewDyckPath m k) :
    m % 2 = k % 2 := by
  rcases length_sub_skewEndHeight_even p.1 with ⟨d, hd⟩
  rw [p.length_val, p.skewEndHeight_val] at hd; omega

/-- No partial skew Dyck path can return to level `0` in an odd number of steps `2 * n + 1`. -/
theorem isEmpty_partialSkewDyckPath_odd_zero (n : ℕ) :
    IsEmpty (PartialSkewDyckPath (2 * n + 1) 0) :=
  ⟨fun p ↦ by have := p.length_mod_two_eq; omega⟩
/-- The number of partial skew Dyck paths of odd length `2 * n + 1` ending at level `0` is zero. -/
@[simp] theorem card_partialSkewDyckPath_odd_zero (n : ℕ) :
    Fintype.card (PartialSkewDyckPath (2 * n + 1) 0) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_partialSkewDyckPath_odd_zero n)
/-- No `up--down--left`-avoiding skew Dyck path can return to level `0` in `2 * n + 1` steps. -/
theorem isEmpty_avoidUDLSkewDyckPath_odd_zero (n : ℕ) :
    IsEmpty (AvoidUDLSkewDyckPath (2 * n + 1) 0) :=
  ⟨fun p ↦ (isEmpty_partialSkewDyckPath_odd_zero n).false p.1⟩
/-- The number of `up--down--left`-avoiding skew Dyck paths of odd length `2 * n + 1` ending at
level `0` is zero. -/
@[simp] theorem card_avoidUDLSkewDyckPath_odd_zero (n : ℕ) :
    Fintype.card (AvoidUDLSkewDyckPath (2 * n + 1) 0) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_avoidUDLSkewDyckPath_odd_zero n)

/-! ### 3. 3-layer and 4-layer state automata and combinatorial recurrences -/

/-- Three-layer ending-state alphabet for skew Dyck paths according to the final step type
(empty or `.up`, `.downBlack`, `.downRed`). -/
inductive SkewLayer3 : Type
  | up | downBlack | downRed
  deriving DecidableEq, Repr

namespace SkewLayer3

/-- Finite enumeration of the three states in `SkewLayer3`. -/
instance instFintype : Fintype SkewLayer3 where
  elems := ⟨[SkewLayer3.up, SkewLayer3.downBlack, SkewLayer3.downRed], by decide⟩
  complete L := by cases L <;> simp

@[simp, grind =] theorem card : Fintype.card SkewLayer3 = 3 := rfl

/-- Sum over `SkewLayer3` expanded into its three constructors. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (φ : SkewLayer3 → M) :
    ∑ L : SkewLayer3, φ L = φ .up + φ .downBlack + φ .downRed := by
  rw [show (Finset.univ : Finset SkewLayer3) = {.up, .downBlack, .downRed} from rfl]
  simp [add_assoc]

end SkewLayer3

/-- Classify a partial skew Dyck path into `SkewLayer3` according to its last step (mapping the
empty path to `.up`). -/
def classifySkewLayer3 {m n : ℕ} (p : PartialSkewDyckPath m n) : SkewLayer3 :=
  match p.1.getLast? with
  | none => .up | some .up => .up | some .downBlack => .downBlack | some .downRed => .downRed

theorem classifySkewLayer3_def {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer3 p =
      match p.1.getLast? with
      | none => .up | some .up => .up
      | some .downBlack => .downBlack | some .downRed => .downRed := rfl

/-- Four-layer ending-state alphabet refining `SkewLayer3` to track `up--down--red` transitions:
`.f` (empty or ends with `.up`), `.g` (ends with `[..., .up, .downBlack]`), `.h` (ends with
`.downBlack` not preceded by `.up`), and `.k` (ends with `.downRed`). -/
inductive SkewLayer4 : Type
  | f | g | h | k
  deriving DecidableEq, Repr

namespace SkewLayer4

/-- Finite enumeration of the four states in `SkewLayer4`. -/
instance instFintype : Fintype SkewLayer4 where
  elems := ⟨[SkewLayer4.f, SkewLayer4.g, SkewLayer4.h, SkewLayer4.k], by decide⟩
  complete L := by cases L <;> simp

@[simp, grind =] theorem card : Fintype.card SkewLayer4 = 4 := rfl

/-- Sum over `SkewLayer4` expanded into its four constructors. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (φ : SkewLayer4 → M) :
    ∑ L : SkewLayer4, φ L = φ .f + φ .g + φ .h + φ .k := by
  rw [show (Finset.univ : Finset SkewLayer4) = {.f, .g, .h, .k} from rfl]; simp [add_assoc]

/-- Forgetful projection from the 4-layer state automaton to the 3-layer state automaton. -/
def toLayer3 : SkewLayer4 → SkewLayer3
  | .f => .up | .g => .downBlack | .h => .downBlack | .k => .downRed

@[simp, grind =] theorem toLayer3_f : SkewLayer4.f.toLayer3 = .up := rfl
@[simp, grind =] theorem toLayer3_g : SkewLayer4.g.toLayer3 = .downBlack := rfl
@[simp, grind =] theorem toLayer3_h : SkewLayer4.h.toLayer3 = .downBlack := rfl
@[simp, grind =] theorem toLayer3_k : SkewLayer4.k.toLayer3 = .downRed := rfl

end SkewLayer4

/-- Classify a partial skew Dyck path into one of the four automaton layers `SkewLayer4` (`f`, `g`,
`h`, `k`). -/
def classifySkewLayer4 {m n : ℕ} (p : PartialSkewDyckPath m n) : SkewLayer4 :=
  match p.1.reverse with
  | [] => .f | .up :: _ => .f | .downBlack :: .up :: _ => .g
  | .downBlack :: _ => .h | .downRed :: _ => .k

theorem classifySkewLayer4_def {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer4 p =
      match p.1.reverse with
      | [] => .f | .up :: _ => .f | .downBlack :: .up :: _ => .g
      | .downBlack :: _ => .h | .downRed :: _ => .k := rfl

@[simp, grind =] theorem toLayer3_classifySkewLayer4 {m n : ℕ} (p : PartialSkewDyckPath m n) :
    (classifySkewLayer4 p).toLayer3 = classifySkewLayer3 p := by
  rw [classifySkewLayer4_def, classifySkewLayer3_def, ← List.head?_reverse]
  rcases hr : p.1.reverse with _ | ⟨s, _ | ⟨t, rest⟩⟩ <;>
    (try cases s) <;> (try cases t) <;> rfl

/-- Refined count of partial skew Dyck paths of length `m` ending at height `n` in layer `L` with
exactly `c` contiguous occurrences of `[.up, .downBlack, .downRed]`. -/
def skewWalkCount (m n : ℕ) (L : SkewLayer4) (c : ℕ) : ℕ :=
  Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = L ∧ countUDL p.1 = c }

theorem skewWalkCount_def (m n : ℕ) (L : SkewLayer4) (c : ℕ) :
    skewWalkCount m n L c =
      Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = L ∧ countUDL p.1 = c } :=
  rfl

/-- Count of `up--down--left`-avoiding partial skew Dyck paths of length `m` ending at height `n`
in layer `L`. -/
def avoidSkewWalkCount (m n : ℕ) (L : SkewLayer4) : ℕ :=
  skewWalkCount m n L 0

theorem avoidSkewWalkCount_def (m n : ℕ) (L : SkewLayer4) :
    avoidSkewWalkCount m n L = skewWalkCount m n L 0 := rfl

private lemma card_subtype_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : α → Prop) [DecidablePred P] :
    (∑ b : β, Fintype.card { a : α // f a = b ∧ P a }) = Fintype.card { a : α // P a } := by
  symm; rw [← Fintype.card_sigma]
  exact Fintype.card_congr ⟨fun ⟨a, hp⟩ ↦ ⟨f a, ⟨a, rfl, hp⟩⟩, fun ⟨_, ⟨a, _, hp⟩⟩ ↦ ⟨a, hp⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, ⟨_, rfl, _⟩⟩ ↦ rfl⟩

private lemma card_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : Fintype.card α = ∑ b : β, Fintype.card { a : α // f a = b } := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun ⟨_, ⟨a, _⟩⟩ ↦ a,
    fun _ ↦ rfl, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl⟩

private lemma card_subtype_congr {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    Fintype.card { a : α // P a } = Fintype.card { a : α // Q a } :=
  Fintype.card_congr ⟨fun ⟨a, ha⟩ ↦ ⟨a, (h a).mp ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (h a).mpr ha⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_subtype_skewLayer4 {m n : ℕ} (P : PartialSkewDyckPath m n → Prop)
    [DecidablePred P] :
    Fintype.card { p : PartialSkewDyckPath m n // P p } =
      Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = .f ∧ P p } +
        Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = .g ∧ P p } +
        Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = .h ∧ P p } +
        Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = .k ∧ P p } := by
  rw [← card_subtype_fiber classifySkewLayer4 P, SkewLayer4.sum_univ]

/-- Summing `skewWalkCount m k L c` across all four layers `L : SkewLayer4` counts all partial skew
Dyck paths of length `m` ending at height `k` with `countUDL` equal to `c`. -/
theorem sum_skewWalkCount_layer (m k c : ℕ) :
    ∑ L : SkewLayer4, skewWalkCount m k L c =
      Fintype.card { p : PartialSkewDyckPath m k // countUDL p.1 = c } :=
  card_subtype_fiber (classifySkewLayer4 (m := m) (n := k)) (fun p ↦ countUDL p.1 = c)
/-- Summing `avoidSkewWalkCount m k L` across all four layers `L : SkewLayer4` recovers the
cardinality of `AvoidUDLSkewDyckPath m k`. -/
theorem sum_avoidSkewWalkCount_layer (m k : ℕ) :
    ∑ L : SkewLayer4, avoidSkewWalkCount m k L = Fintype.card (AvoidUDLSkewDyckPath m k) := by
  simp only [avoidSkewWalkCount_def, sum_skewWalkCount_layer]
  exact card_subtype_congr fun p ↦ (avoidsUDL_iff_countUDL_eq_zero p.1).symm
/-- Summing `avoidSkewWalkCount (2 * n) 0 L` across all four layers yields `skewDyckAvoidSeq n`. -/
theorem sum_avoidSkewWalkCount_even_zero (n : ℕ) :
    ∑ L : SkewLayer4, avoidSkewWalkCount (2 * n) 0 L = skewDyckAvoidSeq n :=
  sum_avoidSkewWalkCount_layer (2 * n) 0

private lemma countUDL_le_length (w : List SkewDyckStep) : countUDL w ≤ w.length := by
  induction w with
  | nil => simp
  | cons s rest ih => rw [countUDL_cons, List.length_cons]; split_ifs <;> omega

/-- No walk of length `m` can contain more than `m` occurrences of `up--down--red`; hence
`skewWalkCount m n L c = 0` whenever `m < c`. -/
theorem skewWalkCount_eq_zero_of_lt (m n : ℕ) (L : SkewLayer4) {c : ℕ} (hc : m < c) :
    skewWalkCount m n L c = 0 := by
  rw [skewWalkCount_def]
  exact @Fintype.card_eq_zero _ _ ⟨fun ⟨p, _, hcount⟩ ↦ by
    have hle := countUDL_le_length p.1; rw [p.length_val, hcount] at hle; omega⟩

/-- Summing `skewWalkCount m k L c` over `0 ≤ c ≤ m` counts all partial skew Dyck paths of length
`m` ending at height `k` in layer `L`. -/
theorem sum_range_skewWalkCount (m k : ℕ) (L : SkewLayer4) :
    ∑ c ∈ Finset.range (m + 1), skewWalkCount m k L c =
      Fintype.card { p : PartialSkewDyckPath m k // classifySkewLayer4 p = L } := by
  let f : { p : PartialSkewDyckPath m k // classifySkewLayer4 p = L } → Fin (m + 1) :=
    fun p ↦ ⟨countUDL p.1.1, by have h := countUDL_le_length p.1.1; rw [p.1.length_val] at h; omega⟩
  rw [card_eq_sum_fiber f, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ Fintype.card_congr
    ⟨fun ⟨p, hp, hcnt⟩ ↦ ⟨⟨p, hp⟩, Fin.ext hcnt⟩, fun ⟨⟨p, hp⟩, hi⟩ ↦ ⟨p, hp, congrArg Fin.val hi⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Vanishing of `skewWalkCount` above the diagonal `n > m`. -/
theorem skewWalkCount_eq_zero_of_length_lt (m n : ℕ) (L : SkewLayer4) (c : ℕ) (hmn : m < n) :
    skewWalkCount m n L c = 0 := by
  rw [skewWalkCount_def]
  exact @Fintype.card_eq_zero _ _ ⟨fun ⟨p, _⟩ ↦ by have := p.le_length; omega⟩
/-- Vanishing of `avoidSkewWalkCount` above the diagonal `n > m`. -/
theorem avoidSkewWalkCount_eq_zero_of_length_lt (m n : ℕ) (L : SkewLayer4) (hmn : m < n) :
    avoidSkewWalkCount m n L = 0 := skewWalkCount_eq_zero_of_length_lt m n L 0 hmn
/-- Vanishing of `skewWalkCount` for odd walk lengths `2 * n + 1` at ending height `0`. -/
@[simp] theorem skewWalkCount_odd_zero (n : ℕ) (L : SkewLayer4) (c : ℕ) :
    skewWalkCount (2 * n + 1) 0 L c = 0 := by
  rw [skewWalkCount_def]
  exact @Fintype.card_eq_zero _ _ ⟨fun ⟨p, _⟩ ↦ (isEmpty_partialSkewDyckPath_odd_zero n).false p⟩
/-- Vanishing of `avoidSkewWalkCount` for odd walk lengths `2 * n + 1` at ending height `0`. -/
@[simp] theorem avoidSkewWalkCount_odd_zero (n : ℕ) (L : SkewLayer4) :
    avoidSkewWalkCount (2 * n + 1) 0 L = 0 := skewWalkCount_odd_zero n L 0

/-! ### Step decomposition helpers and 4-layer recurrences -/

private lemma append_singleton_inj {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : l₁ = l₂ ∧ a = b := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, List.reverse_inj] at hr
  exact ⟨hr.2, hr.1⟩

private lemma singleton_suffix_append_singleton {α : Type*} (a b : α) (l : List α) :
    [a] <:+ l ++ [b] ↔ a = b :=
  ⟨fun ⟨_, hu⟩ ↦ (append_singleton_inj hu).2, fun h ↦ h ▸ ⟨l, rfl⟩⟩

private lemma pair_suffix_append_singleton {α : Type*} (a b c : α) (l : List α) :
    [a, b] <:+ l ++ [c] ↔ [a] <:+ l ∧ b = c := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : (u ++ [a]) ++ [b] = l ++ [c] := by simpa [List.append_assoc] using hu
    obtain ⟨hl, hbc⟩ := append_singleton_inj hu'
    exact ⟨⟨u, hl⟩, hbc⟩
  · rintro ⟨⟨u, rfl⟩, rfl⟩; exact ⟨u, by simp [List.append_assoc]⟩

private lemma pair_infix_append_singleton {α : Type*} (a b s : α) (w : List α) :
    [a, b] <:+: w ++ [s] ↔ [a, b] <:+: w ∨ ([a] <:+ w ∧ b = s) := by
  constructor
  · rintro ⟨l₁, l₂, h⟩
    induction l₂ using List.reverseRecOn with
    | nil =>
      have h' : (l₁ ++ [a]) ++ [b] = w ++ [s] := by simpa [List.append_assoc] using h
      obtain ⟨hw, hbs⟩ := append_singleton_inj h'
      exact Or.inr ⟨⟨l₁, hw⟩, hbs⟩
    | append_singleton l₂' t _ =>
      have h' : (l₁ ++ [a, b] ++ l₂') ++ [t] = w ++ [s] := by simpa [List.append_assoc] using h
      obtain ⟨hw, _⟩ := append_singleton_inj h'
      exact Or.inl ⟨l₁, l₂', hw⟩
  · rintro (h | ⟨⟨l₁, rfl⟩, rfl⟩)
    · exact h.trans (List.prefix_append w [s]).isInfix
    · exact ⟨l₁, [], by simp⟩

private lemma isValidSkewDyckWord_append_singleton {w : List SkewDyckStep} {s : SkewDyckStep}
    {k : ℕ} (hk : skewEndHeight (w ++ [s]) = (k : ℤ)) :
    IsValidSkewDyckWord (w ++ [s]) ↔
      IsValidSkewDyckWord w ∧
        (s = .up → ¬ ([.downRed] <:+ w)) ∧ (s = .downRed → ¬ ([.up] <:+ w)) := by
  have havoid : AvoidsOverlapPair (w ++ [s]) ↔
      AvoidsOverlapPair w ∧
        (s = .up → ¬ ([.downRed] <:+ w)) ∧ (s = .downRed → ¬ ([.up] <:+ w)) := by
    rw [AvoidsOverlapPair, AvoidsOverlapPair, pair_infix_append_singleton,
      pair_infix_append_singleton]
    cases s <;> simp <;> tauto
  rw [IsValidSkewDyckWord, IsValidSkewDyckWord, skewHeights_append_singleton, hk,
    List.forall_mem_append, List.forall_mem_singleton, havoid]
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
  tauto

private lemma countUDL_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    countUDL (w ++ [s]) =
      countUDL w + (if [.up, .downBlack] <:+ w ∧ s = .downRed then 1 else 0) := by
  induction w with
  | nil => simp [countUDL]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, _ | ⟨d, tail⟩⟩
    · cases a <;> cases s <;> decide
    · cases a <;> cases b <;> cases s <;> decide
    · have hpre : ([.up, .downBlack, .downRed] <+: a :: b :: d :: (tail ++ [s])) ↔
          ([.up, .downBlack, .downRed] <+: a :: b :: d :: tail) := by simp
      have hsuf : ([.up, .downBlack] <:+ a :: b :: d :: tail) ↔
          ([.up, .downBlack] <:+ b :: d :: tail) :=
        ⟨fun ⟨l, hl⟩ ↦ by rcases l with _ | ⟨x, xs⟩; · have := congrArg List.length hl; simp at this
                          · simp only [List.cons_append, List.cons.injEq] at hl; exact ⟨xs, hl.2⟩,
         fun ⟨xs, h⟩ ↦ ⟨a :: xs, by simp [h]⟩⟩
      simp only [List.cons_append] at ih ⊢
      rw [countUDL_cons, ih, ← Nat.add_assoc]; simp only [countUDL_cons, hpre, hsuf]

private lemma classifySkewLayer4_eq_f_iff {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer4 p = .f ↔ p.1 = [] ∨ [.up] <:+ p.1 := by
  rw [classifySkewLayer4_def]; rcases hr : p.1.reverse with _ | ⟨s, _ | ⟨t, rest⟩⟩
  · simp [List.reverse_eq_nil_iff.mp hr]
  · rw [show p.1 = [] ++ [s] by simpa using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> simp
  · rw [show p.1 = (rest.reverse ++ [t]) ++ [s] by
      simpa [List.append_assoc] using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> cases t <;> simp

private lemma classifySkewLayer4_eq_g_iff {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer4 p = .g ↔ [.up, .downBlack] <:+ p.1 := by
  rw [classifySkewLayer4_def]; rcases hr : p.1.reverse with _ | ⟨s, _ | ⟨t, rest⟩⟩
  · simp [List.reverse_eq_nil_iff.mp hr]
  · have hns : ¬ ([.up, .downBlack] <:+ p.1) := by
      rw [show p.1 = [s] by simpa using congrArg List.reverse hr]; rintro ⟨_ | _, h⟩ <;> simp at h
    cases s <;> simp [hns]
  · rw [show p.1 = (rest.reverse ++ [t]) ++ [s] by
      simpa [List.append_assoc] using congrArg List.reverse hr,
      pair_suffix_append_singleton, singleton_suffix_append_singleton]; cases s <;> cases t <;> simp

private lemma classifySkewLayer4_eq_h_iff {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer4 p = .h ↔ [.downBlack] <:+ p.1 ∧ ¬ ([.up, .downBlack] <:+ p.1) := by
  rw [← classifySkewLayer4_eq_g_iff, classifySkewLayer4_def]
  rcases hr : p.1.reverse with _ | ⟨s, _ | ⟨t, rest⟩⟩
  · simp [List.reverse_eq_nil_iff.mp hr]
  · rw [show p.1 = [] ++ [s] by simpa using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> simp
  · rw [show p.1 = (rest.reverse ++ [t]) ++ [s] by
      simpa [List.append_assoc] using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> cases t <;> simp

private lemma classifySkewLayer4_eq_k_iff {m n : ℕ} (p : PartialSkewDyckPath m n) :
    classifySkewLayer4 p = .k ↔ [.downRed] <:+ p.1 := by
  rw [classifySkewLayer4_def]; rcases hr : p.1.reverse with _ | ⟨s, _ | ⟨t, rest⟩⟩
  · simp [List.reverse_eq_nil_iff.mp hr]
  · rw [show p.1 = [] ++ [s] by simpa using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> simp
  · rw [show p.1 = (rest.reverse ++ [t]) ++ [s] by
      simpa [List.append_assoc] using congrArg List.reverse hr,
      singleton_suffix_append_singleton]; cases s <;> cases t <;> simp

private lemma card_unsnocPartialPath {m k k' : ℕ} (s : SkewDyckStep)
    (hk : (k' : ℤ) + skewStepDelta s = (k : ℤ))
    (P : PartialSkewDyckPath (m + 1) k → Prop) [DecidablePred P]
    (Q : PartialSkewDyckPath m k' → Prop) [DecidablePred Q]
    (hPQ : ∀ (p' : PartialSkewDyckPath m k')
      (h1 : s = .up → ¬ ([.downRed] <:+ p'.1)) (h2 : s = .downRed → ¬ ([.up] <:+ p'.1)),
      P ⟨p'.1 ++ [s],
        (isValidSkewDyckWord_append_singleton
          (by rw [skewEndHeight_append_singleton, p'.skewEndHeight_val, hk])).mpr
          ⟨p'.isValidSkewDyckWord, h1, h2⟩,
        by simp [p'.length_val],
        by rw [skewEndHeight_append_singleton, p'.skewEndHeight_val, hk]⟩ ↔ Q p') :
    Fintype.card { p : PartialSkewDyckPath (m + 1) k // [s] <:+ p.1 ∧ P p } =
      Fintype.card { p' : PartialSkewDyckPath m k' //
        (s = .up → ¬ ([.downRed] <:+ p'.1)) ∧ (s = .downRed → ¬ ([.up] <:+ p'.1)) ∧ Q p' } := by
  let toF : { p : PartialSkewDyckPath (m + 1) k // [s] <:+ p.1 ∧ P p } →
      { p' : PartialSkewDyckPath m k' //
        (s = .up → ¬ ([.downRed] <:+ p'.1)) ∧ (s = .downRed → ¬ ([.up] <:+ p'.1)) ∧ Q p' } :=
    fun ⟨p, hsuf, hp⟩ ↦
      have hne : p.1 ≠ [] := by intro hnil; have hl := p.length_val; simp [hnil] at hl
      have hlast : p.1.getLast hne = s := by rcases hsuf with ⟨u, hu⟩; simp [← hu]
      have hp_eq : p.1.dropLast ++ [s] = p.1 := by
        simpa [hlast] using List.dropLast_append_getLast hne
      have hend' : skewEndHeight p.1.dropLast = (k' : ℤ) := by
        have hend := p.skewEndHeight_val
        rw [← hp_eq, skewEndHeight_append_singleton] at hend; omega
      have hv' := (isValidSkewDyckWord_append_singleton (hp_eq.symm ▸ p.skewEndHeight_val)).mp
        (hp_eq.symm ▸ p.isValidSkewDyckWord)
      let p' : PartialSkewDyckPath m k' := ⟨p.1.dropLast, hv'.1, by simp [p.length_val], hend'⟩
      ⟨p', hv'.2.1, hv'.2.2, (hPQ p' hv'.2.1 hv'.2.2).mp
        ((congrArg P (Subtype.ext hp_eq.symm)).mp hp)⟩
  refine Fintype.card_congr
    { toFun := toF
      invFun := fun ⟨p', h1, h2, hq⟩ ↦
        ⟨⟨p'.1 ++ [s],
            (isValidSkewDyckWord_append_singleton
              (by rw [skewEndHeight_append_singleton, p'.skewEndHeight_val, hk])).mpr
              ⟨p'.isValidSkewDyckWord, h1, h2⟩,
            by simp [p'.length_val],
            by rw [skewEndHeight_append_singleton, p'.skewEndHeight_val, hk]⟩,
          ⟨p'.1, rfl⟩, (hPQ p' h1 h2).mpr hq⟩
      left_inv := fun ⟨p, hsuf, _⟩ ↦ Subtype.ext (Subtype.ext (by
        have hne : p.1 ≠ [] := by intro hnil; have hl := p.length_val; simp [hnil] at hl
        rcases hsuf with ⟨u, hu⟩
        have hlast : p.1.getLast hne = s := by simp [← hu]
        simpa [toF, hlast] using List.dropLast_append_getLast hne))
      right_inv := fun ⟨p', _, _, _⟩ ↦ Subtype.ext (Subtype.ext (by simp [toF])) }

/-- Base case at `m = 0`: the unique partial skew Dyck path of length `0` is the empty walk at
height `0`, lying in layer `.f` with `0` occurrences of `up--down--red`. -/
@[simp, grind =]
theorem skewWalkCount_zero_zero_f_zero : skewWalkCount 0 0 .f 0 = 1 := by
  rw [skewWalkCount_def]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨[], by simp⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨w, _, hlen, _⟩, _, _⟩
  exact Subtype.ext (Subtype.ext (List.eq_nil_of_length_eq_zero hlen))

/-- At length `m = 0`, `skewWalkCount 0 n L c` vanishes whenever `n ≠ 0`, `L ≠ .f`, or `c ≠ 0`. -/
theorem skewWalkCount_zero_eq_zero {n : ℕ} {L : SkewLayer4} {c : ℕ}
    (h : n ≠ 0 ∨ L ≠ .f ∨ c ≠ 0) : skewWalkCount 0 n L c = 0 := by
  rw [skewWalkCount_def]
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨p, hL, hc⟩ ↦ ?_⟩
  have hw : p.1 = [] := List.eq_nil_of_length_eq_zero p.length_val
  have hn : n = 0 := by have hh := p.skewEndHeight_val; rw [hw, skewEndHeight_nil] at hh; omega
  have hLf : L = .f := by rw [← hL, classifySkewLayer4_def, hw]; rfl
  have hc0 : c = 0 := by rw [← hc, hw, countUDL_nil]
  rcases h with h1 | h2 | h3 <;> [exact h1 hn; exact h2 hLf; exact h3 hc0]

/-- No nonempty partial skew Dyck path ending at height `0` can lie in layer `.f` (whose nonempty
paths end with an `.up` step from height `-1`). -/
@[simp, grind =]
theorem skewWalkCount_succ_zero_f (m c : ℕ) : skewWalkCount (m + 1) 0 .f c = 0 := by
  rw [skewWalkCount_def]
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨p, hL, _⟩ ↦ ?_⟩
  have hne : p.1 ≠ [] := by intro hnil; have hl := p.length_val; simp [hnil] at hl
  rcases ((classifySkewLayer4_eq_f_iff p).mp hL).resolve_left hne with ⟨w', hw'⟩
  have hend := p.skewEndHeight_val
  rw [← hw', skewEndHeight_append_singleton, skewStepDelta_up] at hend
  have hmem : skewEndHeight w' ∈ skewHeights p.1 := by
    rw [← hw', skewHeights_append_singleton]
    exact List.mem_append_left _ (skewEndHeight_mem_skewHeights w')
  have hnonneg : 0 ≤ skewEndHeight w' := p.isValidSkewDyckWord.1 _ hmem
  omega

private lemma ne_nil_of_endHeight_succ {m n : ℕ} (p : PartialSkewDyckPath m (n + 1)) :
    p.1 ≠ [] := by
  intro hnil; have hh := p.skewEndHeight_val; rw [hnil, skewEndHeight_nil] at hh; omega

private lemma card_layer_and_eq {m n : ℕ} (L : SkewLayer4) (c : ℕ)
    {P : PartialSkewDyckPath m n → Prop} [DecidablePred P]
    (h : ∀ p, classifySkewLayer4 p = L → (P p ↔ countUDL p.1 = c)) :
    Fintype.card { p : PartialSkewDyckPath m n // classifySkewLayer4 p = L ∧ P p } =
      skewWalkCount m n L c :=
  card_subtype_congr fun p ↦ and_congr_right (h p)

/-- Combinatorial step recurrence for layer `.f` at height `n + 1`: appending an `.up` step is
valid from layers `.f`, `.g`, and `.h` (excluding `.k` to avoid `[.downRed, .up]`) and preserves
`countUDL`. -/
theorem skewWalkCount_succ_succ_f (m n c : ℕ) :
    skewWalkCount (m + 1) (n + 1) .f c =
      skewWalkCount m n .f c + skewWalkCount m n .g c + skewWalkCount m n .h c := by
  rw [skewWalkCount_def, card_subtype_congr (Q := fun p ↦ [.up] <:+ p.1 ∧ countUDL p.1 = c)
      (fun p ↦ by
        have hne : p.1 ≠ [] := by intro hnil; have hl := p.length_val; simp [hnil] at hl
        simp [classifySkewLayer4_eq_f_iff, hne]),
    card_unsnocPartialPath .up (k' := n) (by simp)
      (fun p ↦ countUDL p.1 = c) (fun p' ↦ countUDL p'.1 = c)
      (fun p' _ _ ↦ by simp [countUDL_append_singleton]),
    card_subtype_congr (Q := fun p' ↦ classifySkewLayer4 p' ≠ .k ∧ countUDL p'.1 = c)
      (fun p' ↦ by simp [classifySkewLayer4_eq_k_iff]),
    card_subtype_skewLayer4,
    card_layer_and_eq .f c (fun _ h ↦ by simp [h]),
    card_layer_and_eq .g c (fun _ h ↦ by simp [h]),
    card_layer_and_eq .h c (fun _ h ↦ by simp [h]),
    @Fintype.card_eq_zero _ _ ⟨fun ⟨_, h1, h2, _⟩ ↦ h2 h1⟩, Nat.add_zero]

/-- Combinatorial step recurrence for layer `.g` at height `n`: paths ending with
`[..., .up, .downBlack]` arise bijectively by appending `.downBlack` to paths at height `n + 1` in
layer `.f`. -/
theorem skewWalkCount_succ_g (m n c : ℕ) :
    skewWalkCount (m + 1) n .g c = skewWalkCount m (n + 1) .f c := by
  rw [skewWalkCount_def, skewWalkCount_def,
    card_subtype_congr
      (Q := fun p ↦ [.downBlack] <:+ p.1 ∧ ([.up, .downBlack] <:+ p.1 ∧ countUDL p.1 = c))
      (fun p ↦ by
        rw [classifySkewLayer4_eq_g_iff]
        exact ⟨fun ⟨⟨u, hu⟩, hc⟩ ↦
          ⟨⟨u ++ [.up], by simpa [List.append_assoc] using hu⟩, ⟨u, hu⟩, hc⟩,
          fun ⟨_, hg, hc⟩ ↦ ⟨hg, hc⟩⟩),
    card_unsnocPartialPath .downBlack (k' := n + 1) (by simp)
      (fun p ↦ [.up, .downBlack] <:+ p.1 ∧ countUDL p.1 = c)
      (fun p' ↦ classifySkewLayer4 p' = .f ∧ countUDL p'.1 = c)
      (fun p' _ _ ↦ by
        simp only [pair_suffix_append_singleton, and_true, countUDL_append_singleton,
          reduceCtorEq, and_false, ite_false, Nat.add_zero, classifySkewLayer4_eq_f_iff,
          ne_nil_of_endHeight_succ p', false_or])]
  exact card_subtype_congr fun _ ↦ by simp

/-- Combinatorial step recurrence for layer `.h` at height `n`: paths ending with `.downBlack` not
preceded by `.up` arise bijectively by appending `.downBlack` to paths at height `n + 1` in layers
`.g`, `.h`, or `.k`. -/
theorem skewWalkCount_succ_h (m n c : ℕ) :
    skewWalkCount (m + 1) n .h c =
      skewWalkCount m (n + 1) .g c + skewWalkCount m (n + 1) .h c +
        skewWalkCount m (n + 1) .k c := by
  rw [skewWalkCount_def,
    card_subtype_congr
      (Q := fun p ↦ [.downBlack] <:+ p.1 ∧ (¬ ([.up, .downBlack] <:+ p.1) ∧ countUDL p.1 = c))
      (fun p ↦ by rw [classifySkewLayer4_eq_h_iff, and_assoc]),
    card_unsnocPartialPath .downBlack (k' := n + 1) (by simp)
      (fun p ↦ ¬ ([.up, .downBlack] <:+ p.1) ∧ countUDL p.1 = c)
      (fun p' ↦ classifySkewLayer4 p' ≠ .f ∧ countUDL p'.1 = c)
      (fun p' _ _ ↦ by
        simp only [pair_suffix_append_singleton, and_true, countUDL_append_singleton,
          reduceCtorEq, and_false, ite_false, Nat.add_zero, ne_eq, classifySkewLayer4_eq_f_iff,
          ne_nil_of_endHeight_succ p', false_or]),
    card_subtype_congr (Q := fun p' ↦ classifySkewLayer4 p' ≠ .f ∧ countUDL p'.1 = c)
      (fun _ ↦ by simp),
    card_subtype_skewLayer4,
    @Fintype.card_eq_zero _ _ ⟨fun ⟨_, h1, h2, _⟩ ↦ h2 h1⟩, Nat.zero_add,
    card_layer_and_eq .g c (fun _ h ↦ by simp [h]),
    card_layer_and_eq .h c (fun _ h ↦ by simp [h]),
    card_layer_and_eq .k c (fun _ h ↦ by simp [h])]

private lemma card_succ_k_eq (m n c : ℕ) :
    skewWalkCount (m + 1) n .k c =
      Fintype.card { p' : PartialSkewDyckPath m (n + 1) //
        classifySkewLayer4 p' ≠ .f ∧
          countUDL p'.1 + (if classifySkewLayer4 p' = .g then 1 else 0) = c } := by
  rw [skewWalkCount_def,
    card_subtype_congr (Q := fun p ↦ [.downRed] <:+ p.1 ∧ countUDL p.1 = c)
      (fun p ↦ by rw [classifySkewLayer4_eq_k_iff]),
    card_unsnocPartialPath .downRed (k' := n + 1) (by simp)
      (fun p ↦ countUDL p.1 = c)
      (fun p' ↦ countUDL p'.1 + (if classifySkewLayer4 p' = .g then 1 else 0) = c)
      (fun p' _ _ ↦ by simp [countUDL_append_singleton, classifySkewLayer4_eq_g_iff])]
  exact card_subtype_congr fun p' ↦ by
    simp [classifySkewLayer4_eq_f_iff, ne_nil_of_endHeight_succ p']

/-- Combinatorial step recurrence for layer `.k` at `c = 0`: appending `.downRed` without creating
an `up--down--red` configuration transitions only from layers `.h` and `.k` at height `n + 1`. -/
theorem skewWalkCount_succ_k_zero (m n : ℕ) :
    skewWalkCount (m + 1) n .k 0 =
      skewWalkCount m (n + 1) .h 0 + skewWalkCount m (n + 1) .k 0 := by
  rw [card_succ_k_eq, card_subtype_skewLayer4,
    @Fintype.card_eq_zero _ _ ⟨fun ⟨_, h1, h2, _⟩ ↦ h2 h1⟩,
    @Fintype.card_eq_zero _ _ ⟨fun ⟨_, h1, _, h3⟩ ↦ by simp [h1] at h3⟩,
    card_layer_and_eq .h 0 (fun _ h ↦ by simp [h]),
    card_layer_and_eq .k 0 (fun _ h ↦ by simp [h])]
  simp

/-- Combinatorial step recurrence for layer `.k` at `c + 1`: appending `.downRed` to layer `.g`
increments `countUDL` from `c` to `c + 1`, while appending `.downRed` to layers `.h` and `.k`
preserves `countUDL = c + 1`. -/
theorem skewWalkCount_succ_k_succ (m n c : ℕ) :
    skewWalkCount (m + 1) n .k (c + 1) =
      skewWalkCount m (n + 1) .g c + skewWalkCount m (n + 1) .h (c + 1) +
        skewWalkCount m (n + 1) .k (c + 1) := by
  rw [card_succ_k_eq, card_subtype_skewLayer4,
    @Fintype.card_eq_zero _ _ ⟨fun ⟨_, h1, h2, _⟩ ↦ h2 h1⟩, Nat.zero_add,
    card_layer_and_eq .g c (fun _ h ↦ by simp [h]),
    card_layer_and_eq .h (c + 1) (fun _ h ↦ by simp [h]),
    card_layer_and_eq .k (c + 1) (fun _ h ↦ by simp [h])]

/-- Base case for `avoidSkewWalkCount` at `(0, 0, .f)`. -/
@[simp, grind =] theorem avoidSkewWalkCount_zero_zero_f : avoidSkewWalkCount 0 0 .f = 1 :=
  skewWalkCount_zero_zero_f_zero
/-- Vanishing of `avoidSkewWalkCount 0 n L` whenever `n ≠ 0` or `L ≠ .f`. -/
theorem avoidSkewWalkCount_zero_eq_zero {n : ℕ} {L : SkewLayer4} (h : n ≠ 0 ∨ L ≠ .f) :
    avoidSkewWalkCount 0 n L = 0 := skewWalkCount_zero_eq_zero (h.imp_right Or.inl)
/-- Boundary vanishing `avoidSkewWalkCount (m + 1) 0 .f = 0`. -/
@[simp, grind =] theorem avoidSkewWalkCount_succ_zero_f (m : ℕ) :
    avoidSkewWalkCount (m + 1) 0 .f = 0 := skewWalkCount_succ_zero_f m 0
/-- Step recurrence for `up--down--left`-avoiding walks in layer `.f` at height `n + 1`. -/
theorem avoidSkewWalkCount_succ_succ_f (m n : ℕ) :
    avoidSkewWalkCount (m + 1) (n + 1) .f =
      avoidSkewWalkCount m n .f + avoidSkewWalkCount m n .g + avoidSkewWalkCount m n .h :=
  skewWalkCount_succ_succ_f m n 0
/-- Step recurrence for `up--down--left`-avoiding walks in layer `.g` at height `n`. -/
theorem avoidSkewWalkCount_succ_g (m n : ℕ) :
    avoidSkewWalkCount (m + 1) n .g = avoidSkewWalkCount m (n + 1) .f :=
  skewWalkCount_succ_g m n 0
/-- Step recurrence for `up--down--left`-avoiding walks in layer `.h` at height `n`. -/
theorem avoidSkewWalkCount_succ_h (m n : ℕ) :
    avoidSkewWalkCount (m + 1) n .h =
      avoidSkewWalkCount m (n + 1) .g + avoidSkewWalkCount m (n + 1) .h +
        avoidSkewWalkCount m (n + 1) .k :=
  skewWalkCount_succ_h m n 0
/-- Step recurrence for `up--down--left`-avoiding walks in layer `.k` at height `n` (with the
magenta `.g → .k` transition forbidden). -/
theorem avoidSkewWalkCount_succ_k (m n : ℕ) :
    avoidSkewWalkCount (m + 1) n .k =
      avoidSkewWalkCount m (n + 1) .h + avoidSkewWalkCount m (n + 1) .k :=
  skewWalkCount_succ_k_zero m n

/-! ### Fast recurrence evaluation and small-`n` benchmarks -/

private def skewWalkDP : ℕ → ℕ → SkewLayer4 → ℕ → ℕ
  | 0, 0, .f, 0 => 1
  | 0, _, _, _ => 0
  | _ + 1, 0, .f, _ => 0
  | m + 1, n + 1, .f, c =>
    if m + 1 < n + 1 then 0 else skewWalkDP m n .f c + skewWalkDP m n .g c + skewWalkDP m n .h c
  | m + 1, n, .g, c => if m + 1 < n then 0 else skewWalkDP m (n + 1) .f c
  | m + 1, n, .h, c =>
    if m + 1 < n then 0
    else skewWalkDP m (n + 1) .g c + skewWalkDP m (n + 1) .h c + skewWalkDP m (n + 1) .k c
  | m + 1, n, .k, 0 =>
    if m + 1 < n then 0 else skewWalkDP m (n + 1) .h 0 + skewWalkDP m (n + 1) .k 0
  | m + 1, n, .k, c + 1 =>
    if m + 1 < n then 0
    else skewWalkDP m (n + 1) .g c + skewWalkDP m (n + 1) .h (c + 1) +
      skewWalkDP m (n + 1) .k (c + 1)

private lemma skewWalkCount_eq_skewWalkDP (m n : ℕ) (L : SkewLayer4) (c : ℕ) :
    skewWalkCount m n L c = skewWalkDP m n L c := by
  induction m generalizing n L c with
  | zero =>
    rcases n with _ | n
    · cases L
      · rcases c with _ | c
        · exact skewWalkCount_zero_zero_f_zero
        · exact skewWalkCount_zero_eq_zero (Or.inr (Or.inr (Nat.succ_ne_zero c)))
      · exact skewWalkCount_zero_eq_zero (Or.inr (Or.inl (by decide)))
      · exact skewWalkCount_zero_eq_zero (Or.inr (Or.inl (by decide)))
      · exact skewWalkCount_zero_eq_zero (Or.inr (Or.inl (by decide)))
    · exact skewWalkCount_zero_eq_zero (Or.inl (Nat.succ_ne_zero n))
  | succ m ih =>
    by_cases hmn : m + 1 < n
    · rw [skewWalkCount_eq_zero_of_length_lt (m + 1) n L c hmn]
      cases L with
      | f => rcases n with _ | n <;> [omega; simp [skewWalkDP, hmn]]
      | g | h => simp [skewWalkDP, hmn]
      | k => cases c <;> simp [skewWalkDP, hmn]
    · cases L with
      | f => rcases n with _ | n <;>
          [exact skewWalkCount_succ_zero_f m c;
           simp [skewWalkDP, hmn, skewWalkCount_succ_succ_f, ih]]
      | g => simp [skewWalkDP, hmn, skewWalkCount_succ_g, ih]
      | h => simp [skewWalkDP, hmn, skewWalkCount_succ_h, ih]
      | k => rcases c with _ | c <;>
          [simp [skewWalkDP, hmn, skewWalkCount_succ_k_zero, ih];
           simp [skewWalkDP, hmn, skewWalkCount_succ_k_succ, ih]]

private lemma skewDyckAvoidSeq_eq_dp (n : ℕ) :
    skewDyckAvoidSeq n =
      skewWalkDP (2 * n) 0 .f 0 + skewWalkDP (2 * n) 0 .g 0 +
        skewWalkDP (2 * n) 0 .h 0 + skewWalkDP (2 * n) 0 .k 0 := by
  rw [← sum_avoidSkewWalkCount_even_zero, SkewLayer4.sum_univ]
  simp only [avoidSkewWalkCount_def, skewWalkCount_eq_skewWalkDP]

/-- Benchmark evaluation `skewDyckAvoidSeq 0 = 1` (the empty skew Dyck excursion). -/
@[simp, grind =] theorem skewDyckAvoidSeq_zero : skewDyckAvoidSeq 0 = 1 := by
  rw [skewDyckAvoidSeq_eq_dp]; rfl
/-- Benchmark evaluation `skewDyckAvoidSeq 1 = 1` (`[.up, .downBlack]`). -/
@[simp, grind =] theorem skewDyckAvoidSeq_one : skewDyckAvoidSeq 1 = 1 := by
  rw [skewDyckAvoidSeq_eq_dp]; rfl
/-- Benchmark evaluation `skewDyckAvoidSeq 2 = 2`. -/
theorem skewDyckAvoidSeq_two : skewDyckAvoidSeq 2 = 2 := by rw [skewDyckAvoidSeq_eq_dp]; rfl
/-- Benchmark evaluation `skewDyckAvoidSeq 3 = 6`. -/
theorem skewDyckAvoidSeq_three : skewDyckAvoidSeq 3 = 6 := by rw [skewDyckAvoidSeq_eq_dp]; rfl
/-- Benchmark evaluation `skewDyckAvoidSeq 4 = 20`. -/
theorem skewDyckAvoidSeq_four : skewDyckAvoidSeq 4 = 20 := by rw [skewDyckAvoidSeq_eq_dp]; rfl
/-- Exactly `1` skew Dyck excursion of length `4` contains `1` occurrence of `up--down--left`
(namely `[.up, .up, .downBlack, .downRed]`). -/
theorem sum_skewWalkCount_four_zero_one : ∑ L : SkewLayer4, skewWalkCount 4 0 L 1 = 1 := by
  rw [SkewLayer4.sum_univ]; simp only [skewWalkCount_eq_skewWalkDP]; rfl
/-- Exactly `4` skew Dyck excursions of length `6` contain `1` occurrence of `up--down--left`. -/
theorem sum_skewWalkCount_six_zero_one : ∑ L : SkewLayer4, skewWalkCount 6 0 L 1 = 4 := by
  rw [SkewLayer4.sum_univ]; simp only [skewWalkCount_eq_skewWalkDP]; rfl

end Papers.arxiv_2203_10516
