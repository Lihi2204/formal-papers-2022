module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.SRE
public import Papers.arxiv_2209_04244.SMSOEquiv
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Guarded S-MSO Windows and Window Expressions

This module formalizes Section 3 and the first half of Appendix B (`main.tex:534-603, 1468-1553`)
of arXiv:2209.04244 (*WEX: Formal Specifications for Windows in Stream Processing*):
guarded S-MSO window specifications (Definition 6), future-agnosticism (`main.tex:579-580`),
window expressions (Definition 7), the translation from guarded S-MSO to window expressions
(`lem:WSMSOToExpr`), the boundary counterexample at `i_b = k`, and the optional-prefix extension
covering `i_b = k`. The converse translation `lem:ExprToWSMSO` lives in
`Papers.arxiv_2209_04244.WindowExprToSMSO`.

## Main definitions

* `Papers.arxiv_2209_04244.GuardedSMSO`: Guarded S-MSO formulas (Equation (1),
  `main.tex:550-559`) with designated window-endpoint free variables `x_b` (index `0`) and
  `x_e` (index `1`).
* `Papers.arxiv_2209_04244.GuardedSMSO.RecognizesWindow`: Definition 6 (`main.tex:565-575`).
* `Papers.arxiv_2209_04244.WindowExpr`, `Papers.arxiv_2209_04244.WindowExpr.RecognizesWindow`:
  Definition 7 (`main.tex:592-602`), using `w.take i_b` (equal to `wordSlice w 0 (i_b - 1)` for
  `1 ≤ i_b ≤ w.length`, and `[]` at `i_b = 0`) to avoid `ℕ`-truncation at `k = 0`.
* `Papers.arxiv_2209_04244.OptWindowExpr`: Optional-prefix window expressions allowing an empty
  length-`k` prefix at `i_b = k`.

## Main results

* `Papers.arxiv_2209_04244.GuardedSMSO.future_agnostic`: Whether `(i_b, i_e)` is recognized
  by a guarded S-MSO formula in `w` depends only on `w[0:i_e]` (`main.tex:579-580`).
* `Papers.arxiv_2209_04244.windowExpr_start_k_counterexample`: At the boundary `i_b = k`,
  guarded S-MSO recognizes `(k, k)` whereas no `WindowExpr` can because `w.take k` has length
  `k < k + 1`.
* `Papers.arxiv_2209_04244.guardedSMSO_to_windowExpr`: `lem:WSMSOToExpr`
  (`main.tex:1469-1553`) for all valid strict-prefix windows `k + 1 ≤ i_b ≤ i_e < w.length`.
* `Papers.arxiv_2209_04244.guardedSMSO_to_optWindowExpr`: Exact translation to `OptWindowExpr`
  for all `k ≤ i_b ≤ i_e < w.length` (including `i_b = k`).
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Guarded S-MSO (Definition 6, `main.tex:550-580`) -/

/-- Guarded fragment of S-MSO for defining windows (Equation (1), `main.tex:550-559`).
Index `0 : Fin (m + 2)` denotes `x_b` (window start), index `1 : Fin (m + 2)` denotes `x_e`
(window end), and every quantifier is bounded by `x_e`. -/
inductive GuardedSMSO (Ψ : Type*) : ℕ → ℕ → Type _ where
  /-- Atomic lookback guard `[φ](x)`. -/
  | guard {m n : ℕ} : Ψ → Fin (m + 2) → GuardedSMSO Ψ m n
  /-- Strict linear order `x < y`. -/
  | lt {m n : ℕ} : Fin (m + 2) → Fin (m + 2) → GuardedSMSO Ψ m n
  /-- Second-order membership `X(x)`. -/
  | mem {m n : ℕ} : Fin (m + 2) → Fin n → GuardedSMSO Ψ m n
  /-- Negation `¬φ`. -/
  | not {m n : ℕ} : GuardedSMSO Ψ m n → GuardedSMSO Ψ m n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {m n : ℕ} : GuardedSMSO Ψ m n → GuardedSMSO Ψ m n → GuardedSMSO Ψ m n
  /-- Bounded first-order existential `∃ x ≤ x_e, φ`. -/
  | exLe {m n : ℕ} : GuardedSMSO Ψ (m + 1) n → GuardedSMSO Ψ m n
  /-- Bounded second-order existential `∃ X ⊆ [0, x_e], φ`. -/
  | exSub {m n : ℕ} : GuardedSMSO Ψ m (n + 1) → GuardedSMSO Ψ m n

namespace GuardedSMSO

variable {α Ψ : Type*} {k m n : ℕ}

/-- Desugaring a guarded S-MSO formula into an ordinary S-MSO formula (`main.tex:560-563`). -/
def toSMSO : {m n : ℕ} → GuardedSMSO Ψ m n → SMSOFormula Ψ (m + 2) n
  | _, _, .guard φ x => .guard φ x
  | _, _, .lt x y => .lt x y
  | _, _, .mem x X => .mem x X
  | _, _, .not φ => .not φ.toSMSO
  | _, _, .or φ ψ => SMSOFormula.or φ.toSMSO ψ.toSMSO
  | m, _, .exLe φ =>
      .ex (.and (SMSOFormula.le (Fin.last (m + 2)) (1 : Fin (m + 3))) φ.toSMSO)
  | m, n, .exSub φ =>
      .exSet (.and
        (SMSOFormula.all (SMSOFormula.imp (.mem (Fin.last (m + 2)) (Fin.last n))
          (SMSOFormula.le (Fin.last (m + 2)) (1 : Fin (m + 3)))))
        φ.toSMSO)

/-- Derived conjunction `φ ∧ ψ` in guarded S-MSO. -/
def and (φ ψ : GuardedSMSO Ψ m n) : GuardedSMSO Ψ m n :=
  .not (.or (.not φ) (.not ψ))

/-- Derived implication `φ → ψ` in guarded S-MSO. -/
def imp (φ ψ : GuardedSMSO Ψ m n) : GuardedSMSO Ψ m n :=
  .or (.not φ) ψ

/-- Derived bounded universal first-order quantifier `∀ x ≤ x_e, φ`. -/
def allLe (φ : GuardedSMSO Ψ (m + 1) n) : GuardedSMSO Ψ m n :=
  .not (.exLe (.not φ))

/-- Derived equality `x = y`. -/
def eq (x y : Fin (m + 2)) : GuardedSMSO Ψ m n :=
  and (.not (.lt x y)) (.not (.lt y x))

/-- Derived `x ≤ y`. -/
def le (x y : Fin (m + 2)) : GuardedSMSO Ψ m n :=
  .not (.lt y x)

/-- Derived `⊥` (`x_b < x_b`). -/
def bot : GuardedSMSO Ψ m n :=
  .lt 0 0

/-- Derived `⊤`. -/
def top : GuardedSMSO Ψ m n :=
  .not bot

/-- Finite conjunction over a list of guarded S-MSO formulas. -/
def bigAnd : List (GuardedSMSO Ψ m n) → GuardedSMSO Ψ m n
  | [] => top
  | φ :: l => and φ (bigAnd l)

/-- Finite disjunction over a list of guarded S-MSO formulas. -/
def bigOr : List (GuardedSMSO Ψ m n) → GuardedSMSO Ψ m n
  | [] => bot
  | φ :: l => .or φ (bigOr l)

/-- Existentially quantify `r` bounded second-order variables `⊆ [0, x_e]`. -/
def exSubs : {r : ℕ} → GuardedSMSO Ψ m r → GuardedSMSO Ψ m 0
  | 0, φ => φ
  | _ + 1, φ => exSubs (.exSub φ)

/-- A guarded S-MSO window specification `φ(x_b, x_e)` recognizes `(i_b, i_e)` in `w` if
`k ≤ i_b ≤ i_e < w.length` and `w, {x_b ↦ i_b, x_e ↦ i_e} ⊨ φ` (Definition 6,
`main.tex:565-575`). -/
def RecognizesWindow (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : GuardedSMSO Ψ 0 0)
    (w : List α) (i_b i_e : ℕ) : Prop :=
  ∃ h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length,
    φ.toSMSO.Realize 𝒜 w
      ![⟨i_b - k, by rw [length_blockList]; omega⟩,
        ⟨i_e - k, by rw [length_blockList]; omega⟩]
      Fin.elim0

/-- Valid window index bounds implied by `GuardedSMSO.RecognizesWindow`. -/
theorem recognizesWindow_bounds (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : GuardedSMSO Ψ 0 0)
    (w : List α) {i_b i_e : ℕ} (h : φ.RecognizesWindow 𝒜 w i_b i_e) :
    k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length :=
  h.1

/-- Realization of a guarded atomic lookback guard `[ψ](x)`. -/
theorem realize_guard (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (ψ : Ψ) (x : Fin (m + 2))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (guard ψ x : GuardedSMSO Ψ m n).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      𝒜.models (bs[(v x).val]'(v x).isLt) ψ := by
  simp [toSMSO]

/-- Realization of a guarded strict order atom `x < y`. -/
theorem realize_lt (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin (m + 2))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (lt x y : GuardedSMSO Ψ m n).toSMSO.RealizeBlocks 𝒜 bs v V ↔ v x < v y := by
  simp [toSMSO]

/-- Realization of a guarded membership atom `X(x)`. -/
theorem realize_mem (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x : Fin (m + 2)) (X : Fin n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (mem x X : GuardedSMSO Ψ m n).toSMSO.RealizeBlocks 𝒜 bs v V ↔ v x ∈ V X := by
  simp [toSMSO]

/-- Realization of guarded negation `¬φ`. -/
theorem realize_not (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : GuardedSMSO Ψ m n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (not φ).toSMSO.RealizeBlocks 𝒜 bs v V ↔ ¬ φ.toSMSO.RealizeBlocks 𝒜 bs v V := by
  simp [toSMSO]

/-- Realization of bounded existential quantification `∃ x ≤ x_e, φ`. -/
theorem realize_exLe (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : GuardedSMSO Ψ (m + 1) n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (exLe φ).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      ∃ i : Fin bs.length, i ≤ v 1 ∧ φ.toSMSO.RealizeBlocks 𝒜 bs (Fin.snoc v i) V := by
  have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
  simp only [toSMSO, SMSOFormula.realizeBlocks_ex, SMSOFormula.realizeBlocks_and,
    SMSOFormula.realizeBlocks_le, Fin.snoc_last, h1, Fin.snoc_castSucc]

/-- Explicit unfolding of `GuardedSMSO.RecognizesWindow` under valid window indices. -/
theorem recognizesWindow_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : GuardedSMSO Ψ 0 0)
    (w : List α) {i_b i_e : ℕ} (h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length) :
    φ.RecognizesWindow 𝒜 w i_b i_e ↔
      φ.toSMSO.RealizeBlocks 𝒜 (blockList k w)
        ![⟨i_b - k, by rw [length_blockList]; omega⟩,
          ⟨i_e - k, by rw [length_blockList]; omega⟩]
        Fin.elim0 := by
  constructor
  · rintro ⟨_, hr⟩
    exact (SMSOFormula.realize_iff _ _ _ _ _).mp hr
  · intro hr
    exact ⟨h, (SMSOFormula.realize_iff _ _ _ _ _).mpr hr⟩

/-- Realization of `toSMSO` on the derived guarded connectives and quantifiers. -/
theorem realize_and (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ ψ : GuardedSMSO Ψ m n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (and φ ψ).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      φ.toSMSO.RealizeBlocks 𝒜 bs v V ∧ ψ.toSMSO.RealizeBlocks 𝒜 bs v V := by
  simp only [and, toSMSO, SMSOFormula.realizeBlocks_not, SMSOFormula.realizeBlocks_or]
  tauto

/-- Realization of guarded implication. -/
theorem realize_imp (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ ψ : GuardedSMSO Ψ m n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (imp φ ψ).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      (φ.toSMSO.RealizeBlocks 𝒜 bs v V → ψ.toSMSO.RealizeBlocks 𝒜 bs v V) := by
  simp only [imp, toSMSO, SMSOFormula.realizeBlocks_or, SMSOFormula.realizeBlocks_not]
  tauto

/-- Realization of bounded universal first-order quantification `∀ x ≤ x_e, φ`. -/
theorem realize_allLe (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : GuardedSMSO Ψ (m + 1) n)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (allLe φ).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      ∀ i : Fin bs.length, i ≤ v 1 → φ.toSMSO.RealizeBlocks 𝒜 bs (Fin.snoc v i) V := by
  have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
  simp only [allLe, toSMSO, SMSOFormula.realizeBlocks_not, SMSOFormula.realizeBlocks_ex,
    SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_le, Fin.snoc_last, h1,
    Fin.snoc_castSucc, not_exists, not_and, not_not]

/-- Realization of guarded equality `x = y`. -/
theorem realize_eq (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin (m + 2))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (eq x y : GuardedSMSO Ψ m n).toSMSO.RealizeBlocks 𝒜 bs v V ↔ v x = v y := by
  simp only [eq, and, toSMSO, SMSOFormula.realizeBlocks_not, SMSOFormula.realizeBlocks_or,
    SMSOFormula.realizeBlocks_lt]
  constructor
  · intro h
    have h1 : ¬ v x < v y := fun hlt ↦ h (Or.inl (not_not.mpr hlt))
    have h2 : ¬ v y < v x := fun hlt ↦ h (Or.inr (not_not.mpr hlt))
    exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  · intro h
    rw [h]; simp

/-- Realization of guarded inequality `x ≤ y`. -/
theorem realize_le (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin (m + 2))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (le x y : GuardedSMSO Ψ m n).toSMSO.RealizeBlocks 𝒜 bs v V ↔ v x ≤ v y := by
  simp [le, toSMSO]

/-- Realization of `GuardedSMSO.bigOr`. -/
theorem realize_bigOr (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (l : List (GuardedSMSO Ψ m n))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (bigOr l).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      ∃ φ ∈ l, φ.toSMSO.RealizeBlocks 𝒜 bs v V := by
  induction l with
  | nil => simp [bigOr, bot, toSMSO]
  | cons φ l ih => simp [bigOr, toSMSO, SMSOFormula.realizeBlocks_or, ih]

/-- Realization of `GuardedSMSO.bigAnd`. -/
theorem realize_bigAnd (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (l : List (GuardedSMSO Ψ m n))
    (v : Fin (m + 2) → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (bigAnd l).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      ∀ φ ∈ l, φ.toSMSO.RealizeBlocks 𝒜 bs v V := by
  induction l with
  | nil => simp [bigAnd, top, bot, toSMSO]
  | cons φ l ih =>
    rw [bigAnd, realize_and, ih]
    simp

/-- Realization of `GuardedSMSO.exSubs`. -/
theorem realize_exSubs (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) {r : ℕ} (φ : GuardedSMSO Ψ m r)
    (v : Fin (m + 2) → Fin bs.length) (V : Fin 0 → Set (Fin bs.length)) :
    (exSubs φ).toSMSO.RealizeBlocks 𝒜 bs v V ↔
      ∃ W : Fin r → Set (Fin bs.length),
        (∀ q t, t ∈ W q → t ≤ v 1) ∧ φ.toSMSO.RealizeBlocks 𝒜 bs v W := by
  induction r with
  | zero =>
    constructor
    · intro h; exact ⟨V, fun q ↦ Fin.elim0 q, h⟩
    · rintro ⟨W, _, hW⟩
      have : W = V := funext fun q ↦ Fin.elim0 q
      exact this ▸ hW
  | succ r ih =>
    rw [exSubs, ih]
    have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
    simp only [toSMSO, SMSOFormula.realizeBlocks_exSet, SMSOFormula.realizeBlocks_and,
      SMSOFormula.realizeBlocks_all, SMSOFormula.realizeBlocks_imp,
      SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_le,
      Fin.snoc_last, h1, Fin.snoc_castSucc]
    constructor
    · rintro ⟨W, hWb, S, hSb, hφ⟩
      refine ⟨Fin.snoc W S, ?_, hφ⟩
      intro q t ht
      refine Fin.lastCases ?_ ?_ q ht
      · intro ht'; exact hSb t (by simpa using ht')
      · intro q' ht'; exact hWb q' t (by simpa using ht')
    · rintro ⟨W, hWb, hφ⟩
      refine ⟨Fin.init W, fun q t ht ↦ hWb q.castSucc t ht, W (Fin.last r),
        fun t ht ↦ hWb (Fin.last r) t ht, by simpa [Fin.snoc_init_self] using hφ⟩

private lemma realizeBlocks_take_prefix (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    {bs : List (Fin (k + 1) → α)} {p : ℕ} (hp : p ≤ bs.length) :
    ∀ {m n : ℕ} (φ : GuardedSMSO Ψ m n)
      (v : Fin (m + 2) → Fin p)
      (V : Fin n → Set (Fin p)),
      (v 1).val + 1 = p →
      (φ.toSMSO.RealizeBlocks 𝒜 (bs.take p)
        (fun x ↦ Fin.cast (by simp [List.length_take, Nat.min_eq_left hp]) (v x))
        (fun X ↦ { t | Fin.cast (by simp [List.length_take, Nat.min_eq_left hp]) t ∈ V X }) ↔
      φ.toSMSO.RealizeBlocks 𝒜 bs
        (fun x ↦ ⟨(v x).val, lt_of_lt_of_le (v x).isLt hp⟩)
        (fun X ↦ { t | ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ V X })) := by
  intro m n φ
  have hlen : (bs.take p).length = p := by simp [List.length_take, Nat.min_eq_left hp]
  induction φ with
  | @guard m n ψ x =>
    intro v V _
    simp only [toSMSO, SMSOFormula.realizeBlocks_guard, Fin.val_cast, List.getElem_take]
  | @lt m n x y =>
    intro v V _
    simp only [toSMSO, SMSOFormula.realizeBlocks_lt, Fin.lt_def, Fin.val_cast]
  | @mem m n x X =>
    intro v V _
    simp only [toSMSO, SMSOFormula.realizeBlocks_mem, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨(v x).isLt, by simpa using h⟩
    · rintro ⟨_, h⟩
      simpa using h
  | @not m n φ ih =>
    intro v V hxe
    simp only [toSMSO, SMSOFormula.realizeBlocks_not]
    exact not_congr (ih v V hxe)
  | @or m n φ ψ ihφ ihψ =>
    intro v V hxe
    simp only [toSMSO, SMSOFormula.realizeBlocks_or]
    exact or_congr (ihφ v V hxe) (ihψ v V hxe)
  | @exLe m n φ ih =>
    intro v V hxe
    simp only [toSMSO, SMSOFormula.realizeBlocks_ex, SMSOFormula.realizeBlocks_and,
      SMSOFormula.realizeBlocks_le, Fin.snoc_last]
    constructor
    · rintro ⟨i, _, hi⟩
      let i0 : Fin p := Fin.cast hlen i
      have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
      refine ⟨⟨i0.val, lt_of_lt_of_le i0.isLt hp⟩, ?_, ?_⟩
      · rw [h1, Fin.snoc_castSucc]
        change i0.val ≤ (v 1).val
        have := i0.isLt; omega
      · have hsnoc : Fin.snoc (fun x ↦ Fin.cast hlen.symm (v x)) i =
            fun x ↦ Fin.cast hlen.symm (Fin.snoc (α := fun _ ↦ Fin p) v i0 x) := by
          funext x
          refine Fin.lastCases ?_ ?_ x
          · ext; simp [i0]
          · intro x'; ext; simp
        rw [hsnoc] at hi
        have htr := (ih (Fin.snoc v i0) V (by rw [h1, Fin.snoc_castSucc]; exact hxe)).mp hi
        have hsnoc2 : (fun x ↦ (⟨(Fin.snoc (α := fun _ ↦ Fin p) v i0 x).val,
            lt_of_lt_of_le (Fin.snoc (α := fun _ ↦ Fin p) v i0 x).isLt hp⟩ : Fin bs.length)) =
            Fin.snoc (fun x ↦ ⟨(v x).val, lt_of_lt_of_le (v x).isLt hp⟩)
              ⟨i0.val, lt_of_lt_of_le i0.isLt hp⟩ := by
          funext x
          refine Fin.lastCases ?_ ?_ x
          · ext; simp
          · intro x'; ext; simp
        rw [hsnoc2] at htr
        exact htr
    · rintro ⟨i, hle, hi⟩
      have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
      rw [h1, Fin.snoc_castSucc] at hle
      have hip : i.val < p := by
        have hle' : i.val ≤ (v 1).val := hle
        omega
      let i0 : Fin p := ⟨i.val, hip⟩
      refine ⟨Fin.cast hlen.symm i0, ?_, ?_⟩
      · rw [h1, Fin.snoc_castSucc]
        change i0.val ≤ (v 1).val
        exact hle
      · have hsnoc : Fin.snoc (fun x ↦ Fin.cast hlen.symm (v x)) (Fin.cast hlen.symm i0) =
            fun x ↦ Fin.cast hlen.symm (Fin.snoc (α := fun _ ↦ Fin p) v i0 x) := by
          funext x
          refine Fin.lastCases ?_ ?_ x
          · ext; simp
          · intro x'; ext; simp
        rw [hsnoc]
        refine (ih (Fin.snoc v i0) V (by rw [h1, Fin.snoc_castSucc]; exact hxe)).mpr ?_
        have hsnoc2 : (fun x ↦ (⟨(Fin.snoc (α := fun _ ↦ Fin p) v i0 x).val,
            lt_of_lt_of_le (Fin.snoc (α := fun _ ↦ Fin p) v i0 x).isLt hp⟩ : Fin bs.length)) =
            Fin.snoc (fun x ↦ ⟨(v x).val, lt_of_lt_of_le (v x).isLt hp⟩) i := by
          funext x
          refine Fin.lastCases ?_ ?_ x
          · ext; simp [i0]
          · intro x'; ext; simp
        rw [hsnoc2]
        exact hi
  | @exSub m n φ ih =>
    intro v V hxe
    have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
    simp only [toSMSO, SMSOFormula.realizeBlocks_exSet, SMSOFormula.realizeBlocks_and,
      SMSOFormula.realizeBlocks_all, SMSOFormula.realizeBlocks_imp,
      SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_le,
      Fin.snoc_last]
    constructor
    · rintro ⟨S, _, hS⟩
      let S0 : Set (Fin p) := { t | Fin.cast hlen.symm t ∈ S }
      let Sbig : Set (Fin bs.length) := { t | ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ S0 }
      refine ⟨Sbig, ?_, ?_⟩
      · intro i hi
        rcases hi with ⟨hip, _⟩
        rw [h1, Fin.snoc_castSucc]
        change i.val ≤ (v 1).val
        omega
      · have hVsnoc : Fin.snoc (fun X ↦ { t | Fin.cast hlen t ∈ V X }) S =
            fun X ↦ { t | Fin.cast hlen t ∈ Fin.snoc (α := fun _ ↦ Set (Fin p)) V S0 X } := by
          funext X; ext t
          refine Fin.lastCases ?_ ?_ X
          · simp [S0]
          · intro X'; simp
        rw [hVsnoc] at hS
        have htr := (ih v (Fin.snoc V S0) hxe).mp hS
        have hVsnoc2 : (fun X ↦ { t : Fin bs.length |
            ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ Fin.snoc (α := fun _ ↦ Set (Fin p)) V S0 X }) =
            Fin.snoc (fun X ↦ { t : Fin bs.length |
              ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ V X }) Sbig := by
          funext X; ext t
          refine Fin.lastCases ?_ ?_ X
          · simp [Sbig]
          · intro X'; simp
        rw [hVsnoc2] at htr
        exact htr
    · rintro ⟨Sbig, hbound, hS⟩
      let S0 : Set (Fin p) := { t | ⟨t.val, lt_of_lt_of_le t.isLt hp⟩ ∈ Sbig }
      let S : Set (Fin (bs.take p).length) := { t | Fin.cast hlen t ∈ S0 }
      refine ⟨S, ?_, ?_⟩
      · intro i _
        rw [h1, Fin.snoc_castSucc]
        change i.val ≤ (v 1).val
        have := i.isLt; omega
      · have hVsnoc : Fin.snoc (fun X ↦ { t | Fin.cast hlen t ∈ V X }) S =
            fun X ↦ { t | Fin.cast hlen t ∈ Fin.snoc (α := fun _ ↦ Set (Fin p)) V S0 X } := by
          funext X; ext t
          refine Fin.lastCases ?_ ?_ X
          · simp [S]
          · intro X'; simp
        rw [hVsnoc]
        refine (ih v (Fin.snoc V S0) hxe).mpr ?_
        have hVsnoc2 : (fun X ↦ { t : Fin bs.length |
            ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ Fin.snoc (α := fun _ ↦ Set (Fin p)) V S0 X }) =
            Fin.snoc (fun X ↦ { t : Fin bs.length |
              ∃ ht : t.val < p, ⟨t.val, ht⟩ ∈ V X }) Sbig := by
          funext X; ext t
          refine Fin.lastCases ?_ ?_ X
          · simp only [Fin.snoc_last, Set.mem_ofPred_eq, S0]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              have hle := hbound t h
              rw [h1, Fin.snoc_castSucc] at hle
              have hlt : t.val < p := by
                have hle' : t.val ≤ (v 1).val := hle
                omega
              exact ⟨hlt, h⟩
          · intro X'; simp
        rw [hVsnoc2]
        exact hS

/-- Future-agnosticism of guarded S-MSO (`main.tex:579-580`): whether `(i_b, i_e)` is
recognized as a window in `w` by a guarded S-MSO formula `φ(x_b, x_e)` depends only on the
prefix `w[0:i_e]`. -/
theorem future_agnostic (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : GuardedSMSO Ψ 0 0)
    (w : List α) (i_b i_e : ℕ) (h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length) :
    φ.RecognizesWindow 𝒜 w i_b i_e ↔
      φ.RecognizesWindow 𝒜 (wordSlice w 0 i_e) i_b i_e := by
  have hlen_slice : (wordSlice w 0 i_e).length = i_e + 1 := by
    simpa using length_wordSlice (by omega : 0 ≤ i_e) h.2.2
  have hbl_take : blockList k (wordSlice w 0 i_e) = (blockList k w).take (i_e + 1 - k) := by
    apply List.ext_getElem
    · simp only [length_blockList, hlen_slice, List.length_take]
      omega
    · intro t h₁ h₂
      funext j
      rw [getElem_blockList, List.getElem_take, getElem_blockList, getElem_wordSlice]
      simp
  have hp : i_e + 1 - k ≤ (blockList k w).length := by
    rw [length_blockList]; omega
  let v : Fin 2 → Fin (i_e + 1 - k) :=
    ![⟨i_b - k, by omega⟩, ⟨i_e - k, by omega⟩]
  have hxe : (v 1).val + 1 = i_e + 1 - k := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
    omega
  have hmain := realizeBlocks_take_prefix 𝒜 hp φ v Fin.elim0 hxe
  have h1 : φ.RecognizesWindow 𝒜 w i_b i_e ↔
      φ.toSMSO.RealizeBlocks 𝒜 (blockList k w)
        (fun x ↦ ⟨(v x).val, lt_of_lt_of_le (v x).isLt hp⟩)
        (fun X ↦ { t : Fin (blockList k w).length |
          ∃ ht : t.val < i_e + 1 - k,
            (⟨t.val, ht⟩ : Fin (i_e + 1 - k)) ∈ (Fin.elim0 X : Set (Fin (i_e + 1 - k))) }) := by
    rw [recognizesWindow_iff 𝒜 φ w h]
    refine φ.toSMSO.realizeBlocks_congr 𝒜 rfl ?_ (fun X ↦ Fin.elim0 X)
    intro x
    fin_cases x <;> simp [v]
  have h2 : φ.RecognizesWindow 𝒜 (wordSlice w 0 i_e) i_b i_e ↔
      φ.toSMSO.RealizeBlocks 𝒜 ((blockList k w).take (i_e + 1 - k))
        (fun x ↦ Fin.cast (by simp [List.length_take, Nat.min_eq_left hp]) (v x))
        (fun X ↦ { t : Fin ((blockList k w).take (i_e + 1 - k)).length |
          Fin.cast (by simp [List.length_take, Nat.min_eq_left hp]) t ∈
            (Fin.elim0 X : Set (Fin (i_e + 1 - k))) }) := by
    have h' : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < (wordSlice w 0 i_e).length := by
      rw [hlen_slice]; omega
    rw [recognizesWindow_iff 𝒜 φ (wordSlice w 0 i_e) h']
    refine φ.toSMSO.realizeBlocks_congr 𝒜 hbl_take ?_ (fun X ↦ Fin.elim0 X)
    intro x
    fin_cases x <;> simp [v]
  rw [h1, h2]
  exact hmain.symm

end GuardedSMSO

/-! ### Window Expressions (Definition 7, `main.tex:592-602`) -/

/-- For `1 ≤ i_b ≤ w.length`, `w.take i_b` coincides with the inclusive slice `w[0 : i_b - 1]`. -/
theorem take_eq_wordSlice_pred {α : Type*} (w : List α) {i_b : ℕ}
    (h1 : 1 ≤ i_b) (h2 : i_b ≤ w.length) :
    w.take i_b = wordSlice w 0 (i_b - 1) := by
  apply List.ext_getElem
  · rw [List.length_take, length_wordSlice (by omega : 0 ≤ i_b - 1) (by omega)]
    omega
  · intro t ht₁ ht₂
    rw [List.getElem_take, getElem_wordSlice]
    simp

/-- A window expression is a finite set (list) of pairs `(r, r')` of symbolic regular
expressions over `Ψ` (Definition 7, `main.tex:592-597`). -/
abbrev WindowExpr (Ψ : Type*) := List (SRE Ψ × SRE Ψ)

namespace WindowExpr

variable {α Ψ : Type*} {k : ℕ}

/-- A pair `(i_b, i_e)` is recognized as a window in `w` by `R : WindowExpr Ψ` if
`k ≤ i_b ≤ i_e < w.length` and there exists `(r, r') ∈ R` with
`w.take i_b ∈ L(r)` (i.e. `w[0 : i_b - 1] ∈ L(r)` for `i_b ≥ 1`, and `[]` for `i_b = 0`)
and `w[i_b - k : i_e] ∈ L(r')` (`main.tex:598-602`). -/
def RecognizesWindow (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (R : WindowExpr Ψ)
    (w : List α) (i_b i_e : ℕ) : Prop :=
  k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length ∧
    ∃ p ∈ R, w.take i_b ∈ p.1.language 𝒜 ∧
      wordSlice w (i_b - k) i_e ∈ p.2.language 𝒜

/-- Explicit unfolding of `WindowExpr.RecognizesWindow`. -/
theorem recognizesWindow_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (R : WindowExpr Ψ)
    (w : List α) (i_b i_e : ℕ) :
    R.RecognizesWindow 𝒜 w i_b i_e ↔
      k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length ∧
        ∃ p ∈ R, w.take i_b ∈ p.1.language 𝒜 ∧
          wordSlice w (i_b - k) i_e ∈ p.2.language 𝒜 :=
  Iff.rfl

end WindowExpr

/-- Boundary counterexample at `i_b = k`: for EVERY `k : ℕ`, guarded S-MSO formula `⊤`
recognizes `(k, k)` on any word of length `k + 1`, whereas NO `WindowExpr` recognizes `(k, k)`
because the prefix `w.take k` has length `k < k + 1` and every SRE language contains only words
of length `≥ k + 1`. -/
theorem windowExpr_start_k_counterexample {α Ψ : Type*} [Nonempty α] {k : ℕ}
    (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    let φ : GuardedSMSO Ψ 0 0 := GuardedSMSO.top
    ∃ w : List α, φ.RecognizesWindow 𝒜 w k k ∧
      ∀ R : WindowExpr Ψ, ¬ R.RecognizesWindow 𝒜 w k k := by
  intro φ
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨List.replicate (k + 1) a, ?_, ?_⟩
  · refine ⟨⟨le_rfl, le_rfl, by simp⟩, ?_⟩
    rw [SMSOFormula.realize_iff]
    simp [φ, GuardedSMSO.top, GuardedSMSO.bot, GuardedSMSO.toSMSO]
  · intro R ⟨_, _, _, p, _, hpre, _⟩
    have hge := p.1.length_ge_of_mem_language 𝒜 hpre
    have hle : ((List.replicate (k + 1) a).take k).length ≤ k := by simp
    omega

/-! ### `lem:WSMSOToExpr`: Guarded S-MSO to Window Expressions (`main.tex:1469-1553`) -/

section WSMSOToExpr

variable {α Ψ Q : Type*} {k : ℕ}

/-- Prefix automaton `PA_q` extracted from `S` over `𝒜.extendVars 2 0`: accepts prefixes
`w[0 : i_b - 1]` on which `S` transitions from `S.init` to `q` with `(x_b, x_e) = (0, 0)`. -/
private def splitPrefixKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k (𝒜.extendVars 2 0) Q) (q : Q) : KSLA k 𝒜 Q where
  init := S.init
  final := {q}
  delta p p' := S.delta p p' (![false, false], Fin.elim0)

/-- Window automaton `WA_q` extracted from `S` over `𝒜.extendVars 2 0`: starting at `(0, q)`,
reads the window `w[i_b - k : i_e]` with `x_b = 1` on the first block (`i_b`), `x_e = 1` on
the last block (`i_e`), `(0, 0)` in between, and lands in `S.final`. Handles both `i_b = i_e`
and `i_b < i_e`. -/
private noncomputable def splitWindowKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k (𝒜.extendVars 2 0) Q) (q : Q) : KSLA k 𝒜 (Fin 3 × Q) where
  init := (0, q)
  final := { x | x.1 = 2 ∧ x.2 ∈ S.final }
  delta := by
    classical
    exact fun x y ↦ match x.1.val, y.1.val with
      | 0, 2 => if y.2 ∈ S.final then S.delta x.2 y.2 (![true, true], Fin.elim0) else 𝒜.bot
      | 0, 1 => S.delta x.2 y.2 (![true, false], Fin.elim0)
      | 1, 1 => S.delta x.2 y.2 (![false, false], Fin.elim0)
      | 1, 2 => if y.2 ∈ S.final then S.delta x.2 y.2 (![false, true], Fin.elim0) else 𝒜.bot
      | _, _ => 𝒜.bot

private lemma reachable_splitPrefix_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k (𝒜.extendVars 2 0) Q) (q₀ q₁ q₂ : Q)
    (bs : List (Fin (k + 1) → α))
    (ebs : List (Fin (k + 1) → α × (Fin 2 → Bool) × (Fin 0 → Bool)))
    (hlen : ebs.length = bs.length)
    (hfst : ∀ (t : Fin bs.length),
      (fun j ↦ ((ebs[t.val]'(by omega)) j).1) = bs[t.val])
    (htag : ∀ (t : Fin bs.length),
      ((ebs[t.val]'(by omega)) (Fin.last k)).2.1 = ![false, false]) :
    (splitPrefixKSLA 𝒜 S q₀).Reachable q₁ bs q₂ ↔ S.Reachable q₁ ebs q₂ := by
  rw [KSLA.reachable_iff_exists_seq, KSLA.reachable_iff_exists_seq]
  have hstep : ∀ (p₁ p₂ : Q) (t : Fin bs.length),
      𝒜.models (bs[t.val]) ((splitPrefixKSLA 𝒜 S q₀).delta p₁ p₂) ↔
        (𝒜.extendVars 2 0).models (ebs[t.val]'(by omega)) (S.delta p₁ p₂) := by
    intro p₁ p₂ t
    rw [AlphabetTheory.models_extendTag, hfst t]
    have htag2 : ((ebs[t.val]'(by omega)) (Fin.last k)).2 = (![false, false], Fin.elim0) := by
      refine Prod.ext (htag t) ?_
      funext z; exact Fin.elim0 z
    rw [htag2]
    rfl
  constructor
  · rintro ⟨r, hr0, hrl, hrstep⟩
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hc : Fin.cast (by rw [hlen]) (Fin.last ebs.length) = Fin.last bs.length := by
        ext; exact hlen
      rw [hc]; exact hrl
    · intro t
      dsimp only
      exact (hstep _ _ (Fin.cast hlen t)).mp (hrstep (Fin.cast hlen t))
  · rintro ⟨r, hr0, hrl, hrstep⟩
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hc : Fin.cast (by rw [hlen]) (Fin.last bs.length) = Fin.last ebs.length := by
        ext; exact hlen.symm
      rw [hc]; exact hrl
    · intro t
      dsimp only
      exact (hstep _ _ t).mpr (hrstep (Fin.cast hlen.symm t))

private lemma reachable_splitWindow_one_two (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k (𝒜.extendVars 2 0) Q) (q₀ : Q) :
    ∀ (bs : List (Fin (k + 1) → α))
      (ebs : List (Fin (k + 1) → α × (Fin 2 → Bool) × (Fin 0 → Bool)))
      (p qf : Q) (hlen : ebs.length = bs.length),
      bs ≠ [] →
      (∀ t : Fin bs.length, (fun j ↦ ((ebs[t.val]'(by omega)) j).1) = bs[t.val]) →
      (∀ t : Fin bs.length, t.val + 1 < bs.length →
        ((ebs[t.val]'(by omega)) (Fin.last k)).2.1 = ![false, false]) →
      (∀ t : Fin bs.length, t.val + 1 = bs.length →
        ((ebs[t.val]'(by omega)) (Fin.last k)).2.1 = ![false, true]) →
      qf ∈ S.final →
      ((splitWindowKSLA 𝒜 S q₀).Reachable (1, p) bs (2, qf) ↔ S.Reachable p ebs qf) := by
  classical
  intro bs
  induction bs with
  | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
  | cons b bs ih =>
    intro ebs p qf hlen _ hfst hmid hlast hqf
    cases ebs with
    | nil => simp at hlen
    | cons eb ebs' =>
      have hlen' : ebs'.length = bs.length := by simpa using hlen
      have hfst0 : (fun j ↦ (eb j).1) = b := hfst 0
      cases bs with
      | nil =>
        cases ebs' with
        | cons _ _ => simp at hlen'
        | nil =>
          simp only [KSLA.reachable_singleton]
          have hdel : (splitWindowKSLA 𝒜 S q₀).delta (1, p) (2, qf) =
              S.delta p qf (![false, true], Fin.elim0) := by
            simp [splitWindowKSLA, hqf]
          rw [hdel, AlphabetTheory.models_extendTag, hfst0]
          have htag0 : (eb (Fin.last k)).2 = (![false, true], Fin.elim0) := by
            refine Prod.ext (hlast 0 rfl) ?_
            funext z; exact Fin.elim0 z
          rw [htag0]
      | cons b' bs' =>
        rw [KSLA.reachable_cons, KSLA.reachable_cons]
        have htag0 : (eb (Fin.last k)).2 = (![false, false], Fin.elim0) := by
          refine Prod.ext (hmid 0 (by simp)) ?_
          funext z; exact Fin.elim0 z
        constructor
        · rintro ⟨⟨tag, p₁⟩, hp₁, hrest⟩
          fin_cases tag
          · have hbot : (splitWindowKSLA 𝒜 S q₀).delta (1, p) (0, p₁) = 𝒜.bot := by
              simp [splitWindowKSLA]
            exact False.elim (𝒜.models_bot b (by simpa [hbot] using hp₁))
          · have hdel : (splitWindowKSLA 𝒜 S q₀).delta (1, p) (1, p₁) =
                S.delta p p₁ (![false, false], Fin.elim0) := by
              simp [splitWindowKSLA]
            refine ⟨p₁, ?_, (ih ebs' p₁ qf hlen' (List.cons_ne_nil _ _)
              (fun t ↦ hfst t.succ) (fun t ht ↦ hmid t.succ (by simpa using ht))
              (fun t ht ↦ hlast t.succ (by simpa using ht)) hqf).mp hrest⟩
            rw [AlphabetTheory.models_extendTag, hfst0, htag0]
            simpa [hdel] using hp₁
          · rw [KSLA.reachable_cons] at hrest
            rcases hrest with ⟨⟨tag2, p₂⟩, hp₂, _⟩
            have hbot : (splitWindowKSLA 𝒜 S q₀).delta (2, p₁) (tag2, p₂) = 𝒜.bot := by
              fin_cases tag2 <;> simp [splitWindowKSLA]
            exact False.elim (𝒜.models_bot b' (by simpa [hbot] using hp₂))
        · rintro ⟨p₁, hp₁, hrest⟩
          rw [AlphabetTheory.models_extendTag, hfst0, htag0] at hp₁
          have hdel : (splitWindowKSLA 𝒜 S q₀).delta (1, p) (1, p₁) =
              S.delta p p₁ (![false, false], Fin.elim0) := by
            simp [splitWindowKSLA]
          exact ⟨(1, p₁), by rw [hdel]; exact hp₁, (ih ebs' p₁ qf hlen' (List.cons_ne_nil _ _)
            (fun t ↦ hfst t.succ) (fun t ht ↦ hmid t.succ (by simpa using ht))
            (fun t ht ↦ hlast t.succ (by simpa using ht)) hqf).mpr hrest⟩

private lemma reachable_splitWindow_zero_two (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k (𝒜.extendVars 2 0) Q) (q qf : Q)
    (bs : List (Fin (k + 1) → α))
    (ebs : List (Fin (k + 1) → α × (Fin 2 → Bool) × (Fin 0 → Bool)))
    (hlen : ebs.length = bs.length) (hne : bs ≠ [])
    (hfst : ∀ t : Fin bs.length, (fun j ↦ ((ebs[t.val]'(by omega)) j).1) = bs[t.val])
    (htag : ∀ t : Fin bs.length,
      ((ebs[t.val]'(by omega)) (Fin.last k)).2.1 =
        ![decide (t.val = 0), decide (t.val + 1 = bs.length)])
    (hqf : qf ∈ S.final) :
    (splitWindowKSLA 𝒜 S q).Reachable (0, q) bs (2, qf) ↔ S.Reachable q ebs qf := by
  classical
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons b bs =>
    cases ebs with
    | nil => simp at hlen
    | cons eb ebs' =>
      have hlen' : ebs'.length = bs.length := by simpa using hlen
      have hfst0 : (fun j ↦ (eb j).1) = b := hfst 0
      cases bs with
      | nil =>
        cases ebs' with
        | cons _ _ => simp at hlen'
        | nil =>
          simp only [KSLA.reachable_singleton]
          have hdel : (splitWindowKSLA 𝒜 S q).delta (0, q) (2, qf) =
              S.delta q qf (![true, true], Fin.elim0) := by
            simp [splitWindowKSLA, hqf]
          rw [hdel, AlphabetTheory.models_extendTag, hfst0]
          have htag0 : (eb (Fin.last k)).2 = (![true, true], Fin.elim0) := by
            have h0 : (eb (Fin.last k)).2.1 = ![true, true] := htag 0
            refine Prod.ext h0 ?_
            funext z; exact Fin.elim0 z
          rw [htag0]
      | cons b' bs' =>
        rw [KSLA.reachable_cons, KSLA.reachable_cons]
        have htag0 : (eb (Fin.last k)).2 = (![true, false], Fin.elim0) := by
          have h0 : (eb (Fin.last k)).2.1 = ![true, false] := htag 0
          refine Prod.ext h0 ?_
          funext z; exact Fin.elim0 z
        constructor
        · rintro ⟨⟨tag, p₁⟩, hp₁, hrest⟩
          fin_cases tag
          · have hbot : (splitWindowKSLA 𝒜 S q).delta (0, q) (0, p₁) = 𝒜.bot := by
              simp [splitWindowKSLA]
            exact False.elim (𝒜.models_bot b (by simpa [hbot] using hp₁))
          · have hdel : (splitWindowKSLA 𝒜 S q).delta (0, q) (1, p₁) =
                S.delta q p₁ (![true, false], Fin.elim0) := by
              simp [splitWindowKSLA]
            refine ⟨p₁, ?_, (reachable_splitWindow_one_two 𝒜 S q (b' :: bs') ebs' p₁ qf hlen'
              (List.cons_ne_nil _ _) (fun t ↦ hfst t.succ)
              (fun t ht ↦ by
                have h := htag t.succ
                have hne0 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
                have hneL : t.val ≠ bs'.length := by
                  simp only [List.length_cons] at ht; omega
                simpa [hne0, hneL] using h)
              (fun t ht ↦ by
                have h := htag t.succ
                have hne0 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
                have heqL : t.val = bs'.length := by
                  simp only [List.length_cons] at ht; omega
                simpa [hne0, heqL] using h) hqf).mp hrest⟩
            rw [AlphabetTheory.models_extendTag, hfst0, htag0]
            simpa [hdel] using hp₁
          · rw [KSLA.reachable_cons] at hrest
            rcases hrest with ⟨⟨tag2, p₂⟩, hp₂, _⟩
            have hbot : (splitWindowKSLA 𝒜 S q).delta (2, p₁) (tag2, p₂) = 𝒜.bot := by
              fin_cases tag2 <;> simp [splitWindowKSLA]
            exact False.elim (𝒜.models_bot b' (by simpa [hbot] using hp₂))
        · rintro ⟨p₁, hp₁, hrest⟩
          rw [AlphabetTheory.models_extendTag, hfst0, htag0] at hp₁
          have hdel : (splitWindowKSLA 𝒜 S q).delta (0, q) (1, p₁) =
              S.delta q p₁ (![true, false], Fin.elim0) := by
            simp [splitWindowKSLA]
          exact ⟨(1, p₁), by rw [hdel]; exact hp₁,
            (reachable_splitWindow_one_two 𝒜 S q (b' :: bs') ebs' p₁ qf hlen'
              (List.cons_ne_nil _ _) (fun t ↦ hfst t.succ)
              (fun t ht ↦ by
                have h := htag t.succ
                have hne0 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
                have hneL : t.val ≠ bs'.length := by
                  simp only [List.length_cons] at ht; omega
                simpa [hne0, hneL] using h)
              (fun t ht ↦ by
                have h := htag t.succ
                have hne0 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
                have heqL : t.val = bs'.length := by
                  simp only [List.length_cons] at ht; omega
                simpa [hne0, heqL] using h) hqf).mpr hrest⟩

/-- Lemma `lem:WSMSOToExpr` (`main.tex:1469-1553`): every guarded S-MSO formula `φ(x_b, x_e)`
can be translated into a window expression `R` recognizing the exact same set of windows
`(i_b, i_e)` with `k + 1 ≤ i_b ≤ i_e < w.length`. -/
theorem guardedSMSO_to_windowExpr (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (φ : GuardedSMSO Ψ 0 0) :
    ∃ R : WindowExpr Ψ, ∀ (w : List α) (i_b i_e : ℕ),
      k + 1 ≤ i_b → i_b ≤ i_e → i_e < w.length →
      (R.RecognizesWindow 𝒜 w i_b i_e ↔ φ.RecognizesWindow 𝒜 w i_b i_e) := by
  classical
  let S := φ.toSMSO.toKSLA 𝒜
  let _ : Fintype φ.toSMSO.State := SMSOFormula.instFintypeState φ.toSMSO
  let R : WindowExpr Ψ :=
    Finset.univ.toList.map (fun q ↦
      ((splitPrefixKSLA 𝒜 S q).toSRE, (splitWindowKSLA 𝒜 S q).toSRE))
  refine ⟨R, fun w i_b i_e hib hbe he ↦ ?_⟩
  rw [GuardedSMSO.future_agnostic 𝒜 φ w i_b i_e ⟨by omega, hbe, he⟩]
  let w' := wordSlice w 0 i_e
  have hw'_len : w'.length = i_e + 1 := by
    simpa [w'] using length_wordSlice (by omega : 0 ≤ i_e) he
  have hw'_ge : k + 1 ≤ w'.length := by omega
  let v : Fin 2 → Fin (blockList k w').length :=
    ![⟨i_b - k, by rw [length_blockList, hw'_len]; omega⟩,
      ⟨i_e - k, by rw [length_blockList, hw'_len]; omega⟩]
  let ew := encodeWord k w' v Fin.elim0
  have hew_len : (blockList k ew).length = i_e + 1 - k := by
    simp [ew, length_blockList, length_encodeWord, hw'_len]
  have hpre_len : (blockList k (w.take i_b)).length = i_b - k := by
    rw [length_blockList, List.length_take]; omega
  have hwin_len : (blockList k (wordSlice w (i_b - k) i_e)).length = i_e + 1 - i_b := by
    rw [length_blockList, length_wordSlice (by omega : i_b - k ≤ i_e) he]
    omega
  let ebs₁ := (blockList k ew).take (i_b - k)
  let ebs₂ := (blockList k ew).drop (i_b - k)
  have hebs_split : blockList k ew = ebs₁ ++ ebs₂ := (List.take_append_drop _ _).symm
  have hebs₁_len : ebs₁.length = (blockList k (w.take i_b)).length := by
    simp [ebs₁, List.length_take, hew_len, hpre_len]; omega
  have hebs₂_len : ebs₂.length = (blockList k (wordSlice w (i_b - k) i_e)).length := by
    simp [ebs₂, List.length_drop, hew_len, hwin_len]; omega
  have hw'_bl : (blockList k w').length = i_e + 1 - k := by
    rw [length_blockList, hw'_len]
  have hfst₁ : ∀ t : Fin (blockList k (w.take i_b)).length,
      (fun j ↦ ((ebs₁[t.val]'(by omega)) j).1) = (blockList k (w.take i_b))[t.val] := by
    intro t
    have ht_w' : t.val < (blockList k w').length := by have := t.isLt; omega
    have htag := (blockList_encodeWord_tag k w' v Fin.elim0 ⟨t.val, ht_w'⟩).1
    funext j
    have h1 := congr_fun htag j
    simp only [ebs₁, List.getElem_take]
    rw [h1, getElem_blockList, getElem_blockList, getElem_wordSlice, List.getElem_take]
    simp
  have htag₁ : ∀ t : Fin (blockList k (w.take i_b)).length,
      ((ebs₁[t.val]'(by omega)) (Fin.last k)).2.1 = ![false, false] := by
    intro t
    have ht_w' : t.val < (blockList k w').length := by have := t.isLt; omega
    have htag := (blockList_encodeWord_tag k w' v Fin.elim0 ⟨t.val, ht_w'⟩).2.1
    funext x
    simp only [ebs₁, List.getElem_take]
    have hlt_ib : t.val < i_b - k := by have := t.isLt; omega
    rcases (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1) with hx | hx
    · have : x = 0 := Fin.ext hx; subst this
      simp only [Matrix.cons_val_zero]
      cases hb : (((blockList k ew)[t.val]'(by omega)) (Fin.last k)).2.1 0
      · rfl
      · exfalso
        have hEq := (htag 0).mp hb
        have hval := congr_arg Fin.val hEq
        simp [v] at hval; omega
    · have : x = 1 := Fin.ext hx; subst this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      cases hb : (((blockList k ew)[t.val]'(by omega)) (Fin.last k)).2.1 1
      · rfl
      · exfalso
        have hEq := (htag 1).mp hb
        have hval := congr_arg Fin.val hEq
        simp [v] at hval; omega
  have hfst₂ : ∀ t : Fin (blockList k (wordSlice w (i_b - k) i_e)).length,
      (fun j ↦ ((ebs₂[t.val]'(by omega)) j).1) =
        (blockList k (wordSlice w (i_b - k) i_e))[t.val] := by
    intro t
    have ht_w' : i_b - k + t.val < (blockList k w').length := by have := t.isLt; omega
    have htag := (blockList_encodeWord_tag k w' v Fin.elim0 ⟨i_b - k + t.val, ht_w'⟩).1
    funext j
    have h1 := congr_fun htag j
    simp only [ebs₂, List.getElem_drop]
    rw [h1, getElem_blockList, getElem_blockList, getElem_wordSlice, getElem_wordSlice]
    congr 1; dsimp only; omega
  have htag₂ : ∀ t : Fin (blockList k (wordSlice w (i_b - k) i_e)).length,
      ((ebs₂[t.val]'(by omega)) (Fin.last k)).2.1 =
        ![decide (t.val = 0),
          decide (t.val + 1 = (blockList k (wordSlice w (i_b - k) i_e)).length)] := by
    intro t
    have ht_w' : i_b - k + t.val < (blockList k w').length := by have := t.isLt; omega
    have htag := (blockList_encodeWord_tag k w' v Fin.elim0 ⟨i_b - k + t.val, ht_w'⟩).2.1
    funext x
    simp only [ebs₂, List.getElem_drop]
    rcases (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1) with hx | hx
    · have : x = 0 := Fin.ext hx; subst this
      simp only [Matrix.cons_val_zero]
      apply Bool.eq_iff_iff.mpr
      rw [htag 0, decide_eq_true_eq, Fin.ext_iff]
      simp only [v, Matrix.cons_val_zero]
      omega
    · have : x = 1 := Fin.ext hx; subst this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      apply Bool.eq_iff_iff.mpr
      rw [htag 1, decide_eq_true_eq, Fin.ext_iff]
      simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, hwin_len]
      omega
  have hrec_iff : φ.RecognizesWindow 𝒜 w' i_b i_e ↔ ew ∈ S.language := by
    rw [SMSOFormula.accepts_toKSLA_encodeWord 𝒜 φ.toSMSO w' hw'_ge v Fin.elim0]
    have h' : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w'.length := by rw [hw'_len]; omega
    rw [GuardedSMSO.recognizesWindow_iff 𝒜 φ w' h', SMSOFormula.realize_iff]
  rw [hrec_iff, KSLA.mem_language_iff]
  simp only [WindowExpr.RecognizesWindow, R, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  have hpre_ge : k + 1 ≤ (w.take i_b).length := by rw [List.length_take]; omega
  have hwin_ge : k + 1 ≤ (wordSlice w (i_b - k) i_e).length := by
    rw [length_wordSlice (by omega : i_b - k ≤ i_e) he]; omega
  have hwin_ne : blockList k (wordSlice w (i_b - k) i_e) ≠ [] :=
    (blockList_ne_nil_iff k _).mpr hwin_ge
  constructor
  · rintro ⟨_, _, _, _, ⟨q, rfl⟩, hpa, hwa⟩
    dsimp only at hpa hwa
    rw [KSLA.language_toSRE, KSLA.mem_language_iff] at hpa hwa
    rcases hpa with ⟨q₁, hq₁, _, hr₁⟩
    rcases hwa with ⟨⟨tag, qf⟩, ⟨htag_eq, hqf⟩, _, hr₂⟩
    have hq₁_eq : q₁ = q := hq₁
    subst q₁
    have htag_eq' : tag = 2 := htag_eq
    subst tag
    have h1 := (reachable_splitPrefix_iff 𝒜 S q S.init q _ ebs₁ hebs₁_len hfst₁ htag₁).mp hr₁
    have h2 := (reachable_splitWindow_zero_two 𝒜 S q qf _ ebs₂ hebs₂_len hwin_ne hfst₂
      htag₂ hqf).mp hr₂
    refine ⟨qf, hqf, by rw [length_encodeWord]; exact hw'_ge, ?_⟩
    rw [hebs_split, KSLA.reachable_append]
    exact ⟨q, h1, h2⟩
  · rintro ⟨qf, hqf, _, hr⟩
    rw [hebs_split, KSLA.reachable_append] at hr
    rcases hr with ⟨q, hr₁, hr₂⟩
    refine ⟨by omega, hbe, he, _, ⟨q, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [KSLA.language_toSRE, KSLA.mem_language_iff]
      exact ⟨q, rfl, hpre_ge,
        (reachable_splitPrefix_iff 𝒜 S q S.init q _ ebs₁ hebs₁_len hfst₁ htag₁).mpr hr₁⟩
    · dsimp only
      rw [KSLA.language_toSRE, KSLA.mem_language_iff]
      exact ⟨(2, qf), ⟨rfl, hqf⟩, hwin_ge,
        (reachable_splitWindow_zero_two 𝒜 S q qf _ ebs₂ hebs₂_len hwin_ne hfst₂
          htag₂ hqf).mpr hr₂⟩

/-! ### Optional-Prefix Window Expressions (Covering `i_b = k` as well) -/

/-- Extended window expression where the prefix component may be `none` (matching the length-`k`
empty prefix at `i_b = k`) or `some r` (matching `w.take i_b ∈ L(r)` for `i_b ≥ k + 1`). -/
abbrev OptWindowExpr (Ψ : Type*) := List (Option (SRE Ψ) × SRE Ψ)

/-- Recognition semantics of `OptWindowExpr`. -/
def OptWindowExpr.RecognizesWindow (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (R : OptWindowExpr Ψ) (w : List α) (i_b i_e : ℕ) : Prop :=
  k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length ∧
    ∃ p ∈ R,
      (match p.1 with
        | none => i_b = k
        | some r => w.take i_b ∈ r.language 𝒜) ∧
      wordSlice w (i_b - k) i_e ∈ p.2.language 𝒜

/-- Explicit unfolding of `OptWindowExpr.RecognizesWindow`. -/
theorem OptWindowExpr.recognizesWindow_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (R : OptWindowExpr Ψ) (w : List α) (i_b i_e : ℕ) :
    R.RecognizesWindow 𝒜 w i_b i_e ↔
      k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length ∧
        ∃ p ∈ R,
          (match p.1 with
            | none => i_b = k
            | some r => w.take i_b ∈ r.language 𝒜) ∧
          wordSlice w (i_b - k) i_e ∈ p.2.language 𝒜 :=
  Iff.rfl

/-- Exact translation from guarded S-MSO to optional-prefix window expressions on ALL valid
windows `k ≤ i_b ≤ i_e < w.length` (including the boundary `i_b = k`). -/
theorem guardedSMSO_to_optWindowExpr (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (φ : GuardedSMSO Ψ 0 0) :
    ∃ R : OptWindowExpr Ψ, ∀ (w : List α) (i_b i_e : ℕ),
      R.RecognizesWindow 𝒜 w i_b i_e ↔ φ.RecognizesWindow 𝒜 w i_b i_e := by
  classical
  obtain ⟨Rgt, hRgt⟩ := guardedSMSO_to_windowExpr 𝒜 φ
  let S := φ.toSMSO.toKSLA 𝒜
  let _ : Fintype φ.toSMSO.State := SMSOFormula.instFintypeState φ.toSMSO
  let rInit : SRE Ψ := (splitWindowKSLA 𝒜 S S.init).toSRE
  let R : OptWindowExpr Ψ := (none, rInit) :: Rgt.map (fun p ↦ (some p.1, p.2))
  refine ⟨R, fun w i_b i_e ↦ ?_⟩
  by_cases h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length
  · by_cases hik : i_b = k
    · subst i_b
      rw [GuardedSMSO.future_agnostic 𝒜 φ w k i_e h]
      let w' := wordSlice w 0 i_e
      have hw'_len : w'.length = i_e + 1 := by
        simpa [w'] using length_wordSlice (by omega : 0 ≤ i_e) h.2.2
      have hw'_ge : k + 1 ≤ w'.length := by omega
      let v : Fin 2 → Fin (blockList k w').length :=
        ![⟨0, by rw [length_blockList, hw'_len]; omega⟩,
          ⟨i_e - k, by rw [length_blockList, hw'_len]; omega⟩]
      let ew := encodeWord k w' v Fin.elim0
      have hew_len : (blockList k ew).length = (blockList k w').length := by
        simp [ew, length_blockList, length_encodeWord]
      have hwin_eq : wordSlice w (k - k) i_e = w' := by simp [w']
      have hfst : ∀ t : Fin (blockList k w').length,
          (fun j ↦ (((blockList k ew)[t.val]'(by omega)) j).1) = (blockList k w')[t.val] :=
        fun t ↦ (blockList_encodeWord_tag k w' v Fin.elim0 t).1
      have htag : ∀ t : Fin (blockList k w').length,
          (((blockList k ew)[t.val]'(by omega)) (Fin.last k)).2.1 =
            ![decide (t.val = 0), decide (t.val + 1 = (blockList k w').length)] := by
        intro t
        have ht := (blockList_encodeWord_tag k w' v Fin.elim0 t).2.1
        funext x
        rcases (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1) with hx | hx
        · have : x = 0 := Fin.ext hx; subst this
          simp only [Matrix.cons_val_zero]
          apply Bool.eq_iff_iff.mpr
          rw [ht 0, decide_eq_true_eq, Fin.ext_iff]
          simp only [v, Matrix.cons_val_zero]; omega
        · have : x = 1 := Fin.ext hx; subst this
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          apply Bool.eq_iff_iff.mpr
          rw [ht 1, decide_eq_true_eq, Fin.ext_iff]
          simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, length_blockList, hw'_len]
          omega
      have hrec_iff : φ.RecognizesWindow 𝒜 w' k i_e ↔ ew ∈ S.language := by
        rw [SMSOFormula.accepts_toKSLA_encodeWord 𝒜 φ.toSMSO w' hw'_ge v Fin.elim0]
        have h' : k ≤ k ∧ k ≤ i_e ∧ i_e < w'.length := by rw [hw'_len]; omega
        rw [GuardedSMSO.recognizesWindow_iff 𝒜 φ w' h', SMSOFormula.realize_iff]
        refine φ.toSMSO.realizeBlocks_congr 𝒜 rfl ?_ (fun X ↦ Fin.elim0 X)
        intro x
        rcases (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1) with hx | hx
        · have : x = 0 := Fin.ext hx; subst this; simp [v]
        · have : x = 1 := Fin.ext hx; subst this; simp [v]
      rw [hrec_iff, KSLA.mem_language_iff]
      simp only [OptWindowExpr.RecognizesWindow, h, true_and, R, List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨p, (rfl | ⟨p', hp', rfl⟩), h1, h2⟩
        · rw [hwin_eq, KSLA.language_toSRE, KSLA.mem_language_iff] at h2
          rcases h2 with ⟨⟨tag, qf⟩, ⟨htag_eq, hqf⟩, _, hr⟩
          have htag_eq' : tag = 2 := htag_eq
          subst htag_eq'
          have hr' := (reachable_splitWindow_zero_two 𝒜 S S.init qf (blockList k w')
            (blockList k ew) hew_len ((blockList_ne_nil_iff k w').mpr hw'_ge)
            hfst htag hqf).mp hr
          exact ⟨qf, hqf, by rw [length_encodeWord]; exact hw'_ge, hr'⟩
        · exfalso
          have hge := p'.1.length_ge_of_mem_language 𝒜 h1
          have hle : (w.take k).length ≤ k := by simp
          omega
      · rintro ⟨qf, hqf, _, hr⟩
        refine ⟨(none, rInit), Or.inl rfl, trivial, ?_⟩
        rw [hwin_eq, KSLA.language_toSRE, KSLA.mem_language_iff]
        exact ⟨(2, qf), ⟨rfl, hqf⟩, hw'_ge,
          (reachable_splitWindow_zero_two 𝒜 S S.init qf (blockList k w')
            (blockList k ew) hew_len ((blockList_ne_nil_iff k w').mpr hw'_ge)
            hfst htag hqf).mpr hr⟩
    · have hib : k + 1 ≤ i_b := by omega
      rw [← hRgt w i_b i_e hib h.2.1 h.2.2]
      simp only [OptWindowExpr.RecognizesWindow, WindowExpr.RecognizesWindow, h, true_and, R,
        List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨p, (rfl | ⟨p', hp', rfl⟩), h1, h2⟩
        · exact False.elim (hik h1)
        · exact ⟨p', hp', h1, h2⟩
      · rintro ⟨p', hp', h1, h2⟩
        exact ⟨(some p'.1, p'.2), Or.inr ⟨p', hp', rfl⟩, h1, h2⟩
  · constructor
    · rintro ⟨h1, h2, h3, _⟩; exact False.elim (h ⟨h1, h2, h3⟩)
    · rintro ⟨h', _⟩; exact False.elim (h h')

end WSMSOToExpr

end Papers.arxiv_2209_04244
