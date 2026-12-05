module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2202_06234.TransferMatrix

/-!
# Two-Not-Touch Grid Matrix Definitions and Open-Path Bijection

This module defines the general "2 Not Touch" $k \times n$ $0$-$1$ matrix enumeration problem with
fixed column sum `r` and local adjacency restrictions `S ⊆ {(i), (ii), (iii)}` from Section 5 of
George Spahn's *Enumerating solutions to grid based puzzles with a fixed number of rows*
(`arXiv:2202.06234`, lines 134–146), and constructs the canonical bijection between valid
$k \times (n + 1)$ matrices and length-`n` open paths in the column-transition automaton.

## Main declarations

- `Papers.arxiv_2202_06234.TwoNotTouchRule`, `Papers.arxiv_2202_06234.ruleNoColNoRow`
- `Papers.arxiv_2202_06234.colWeight`, `Papers.arxiv_2202_06234.HasNoColAdj`,
  `Papers.arxiv_2202_06234.IsValidColumn`, `Papers.arxiv_2202_06234.ValidColumn`
- `Papers.arxiv_2202_06234.ColCompat`, `Papers.arxiv_2202_06234.ValidColStep`
- `Papers.arxiv_2202_06234.IsTwoNotTouchMatrix`, `Papers.arxiv_2202_06234.TwoNotTouchMatrix`,
  `Papers.arxiv_2202_06234.twoNotTouchCount`
- `Papers.arxiv_2202_06234.twoNotTouchEquivOpenPath`,
  `Papers.arxiv_2202_06234.twoNotTouchCount_succ_eq_sum_walkCount`

## Source correspondence

- `main.tex` (Section 5, lines 134–146):
  $k \times n$ $0$-$1$ matrices with fixed column sum $r$ under restrictions `(i)`–`(iii)` and
  their finite-state column automaton.

## Formalization Notes

In Section 5 of `arXiv:2202.06234` (line 139), the definition of $a_{k,r}(n)$ writes "sum of each
row equal to $r$" whereas lines 135 and 147 specify fixed column sum $r$; see
`Papers.arxiv_2202_06234.TwoNotTouch` (`twoNotTouchFiveTwo_rowSum_one_isEmpty`).
-/

namespace Papers.arxiv_2202_06234

@[expose] public section

section GeneralTwoNotTouch

/-- Subset of local adjacency restrictions for the "2 Not Touch" $0$-$1$ matrix enumeration:
`(i)` no two consecutive `1`s in a column, `(ii)` no two consecutive `1`s in a row, and
`(iii)` no two consecutive `1`s diagonally. -/
@[ext]
structure TwoNotTouchRule where
  /-- Restriction `(i)`: no two vertically adjacent `1`s in the same column. -/
  noColAdj : Bool
  /-- Restriction `(ii)`: no two horizontally adjacent `1`s in the same row. -/
  noRowAdj : Bool
  /-- Restriction `(iii)`: no two diagonally adjacent `1`s in adjacent columns and rows. -/
  noDiagAdj : Bool
  deriving DecidableEq, Repr

/-- The restriction set `S = {(i), (ii)}` (`[1, 1, 0]`): no consecutive `1`s in a column or row,
diagonal adjacency permitted. -/
def ruleNoColNoRow : TwoNotTouchRule :=
  ⟨true, true, false⟩

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ruleNoColNoRow`. -/
theorem ruleNoColNoRow_def : ruleNoColNoRow = ⟨true, true, false⟩ := rfl

/-- The number of `1` (`true`) entries in a length-`k` Boolean column vector. -/
def colWeight {k : ℕ} (c : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ c i = true).card

/-- Definitional unfolding of `Papers.arxiv_2202_06234.colWeight`. -/
theorem colWeight_def {k : ℕ} (c : Fin k → Bool) :
    colWeight c = (Finset.univ.filter fun i : Fin k ↦ c i = true).card := rfl

/-- Predicate that column `c : Fin k → Bool` has no two consecutive `1`s vertically. -/
def HasNoColAdj {k : ℕ} (c : Fin k → Bool) : Prop :=
  ∀ i : Fin k, ∀ hi : i.1 + 1 < k, ¬ (c i = true ∧ c ⟨i.1 + 1, hi⟩ = true)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.HasNoColAdj`. -/
theorem hasNoColAdj_def {k : ℕ} (c : Fin k → Bool) :
    HasNoColAdj c = ∀ i : Fin k, ∀ hi : i.1 + 1 < k,
      ¬ (c i = true ∧ c ⟨i.1 + 1, hi⟩ = true) := rfl

@[simp, grind =]
theorem hasNoColAdj_iff {k : ℕ} {c : Fin k → Bool} :
    HasNoColAdj c ↔ ∀ i : Fin k, ∀ hi : i.1 + 1 < k,
      ¬ (c i = true ∧ c ⟨i.1 + 1, hi⟩ = true) := Iff.rfl

instance instDecidableHasNoColAdj {k : ℕ} (c : Fin k → Bool) : Decidable (HasNoColAdj c) :=
  inferInstanceAs (Decidable (∀ i : Fin k, ∀ hi : i.1 + 1 < k,
    ¬ (c i = true ∧ c ⟨i.1 + 1, hi⟩ = true)))

/-- A valid single column for parameters `(k, r, rule)`: weight equals `r`, and if `rule.noColAdj`
is enabled then no two consecutive entries are `1`. -/
def IsValidColumn (k r : ℕ) (rule : TwoNotTouchRule) (c : Fin k → Bool) : Prop :=
  colWeight c = r ∧ (rule.noColAdj = true → HasNoColAdj c)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.IsValidColumn`. -/
theorem isValidColumn_def (k r : ℕ) (rule : TwoNotTouchRule) (c : Fin k → Bool) :
    IsValidColumn k r rule c = (colWeight c = r ∧ (rule.noColAdj = true → HasNoColAdj c)) := rfl

@[simp, grind =]
theorem isValidColumn_iff {k r : ℕ} {rule : TwoNotTouchRule} {c : Fin k → Bool} :
    IsValidColumn k r rule c ↔ colWeight c = r ∧ (rule.noColAdj = true → HasNoColAdj c) := Iff.rfl

instance instDecidableIsValidColumn (k r : ℕ) (rule : TwoNotTouchRule) (c : Fin k → Bool) :
    Decidable (IsValidColumn k r rule c) :=
  inferInstanceAs (Decidable (colWeight c = r ∧ (rule.noColAdj = true → HasNoColAdj c)))

/-- The finite state type of legal columns for `(k, r, rule)`. -/
def ValidColumn (k r : ℕ) (rule : TwoNotTouchRule) : Type :=
  { c : Fin k → Bool // IsValidColumn k r rule c }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ValidColumn`. -/
theorem validColumn_def (k r : ℕ) (rule : TwoNotTouchRule) :
    ValidColumn k r rule = { c : Fin k → Bool // IsValidColumn k r rule c } := rfl

instance instDecidableEqValidColumn (k r : ℕ) (rule : TwoNotTouchRule) :
    DecidableEq (ValidColumn k r rule) :=
  inferInstanceAs (DecidableEq { c : Fin k → Bool // IsValidColumn k r rule c })

instance instFintypeValidColumn (k r : ℕ) (rule : TwoNotTouchRule) :
    Fintype (ValidColumn k r rule) :=
  Subtype.fintype (IsValidColumn k r rule)

/-- Compatibility relation between two consecutive columns `c₁` and `c₂` under `rule`: enforces
no horizontal adjacency when `rule.noRowAdj = true` and no diagonal adjacency when
`rule.noDiagAdj = true`. -/
def ColCompat {k : ℕ} (rule : TwoNotTouchRule) (c₁ c₂ : Fin k → Bool) : Prop :=
  (rule.noRowAdj = true → ∀ i : Fin k, ¬ (c₁ i = true ∧ c₂ i = true)) ∧
  (rule.noDiagAdj = true → ∀ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
    ¬ (c₁ i = true ∧ c₂ j = true))

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ColCompat`. -/
theorem colCompat_def {k : ℕ} (rule : TwoNotTouchRule) (c₁ c₂ : Fin k → Bool) :
    ColCompat rule c₁ c₂ =
      ((rule.noRowAdj = true → ∀ i : Fin k, ¬ (c₁ i = true ∧ c₂ i = true)) ∧
       (rule.noDiagAdj = true → ∀ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
         ¬ (c₁ i = true ∧ c₂ j = true))) := rfl

@[simp, grind =]
theorem colCompat_iff {k : ℕ} {rule : TwoNotTouchRule} {c₁ c₂ : Fin k → Bool} :
    ColCompat rule c₁ c₂ ↔
      (rule.noRowAdj = true → ∀ i : Fin k, ¬ (c₁ i = true ∧ c₂ i = true)) ∧
      (rule.noDiagAdj = true → ∀ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
        ¬ (c₁ i = true ∧ c₂ j = true)) := Iff.rfl

instance instDecidableColCompat {k : ℕ} (rule : TwoNotTouchRule) :
    DecidableRel (ColCompat (k := k) rule) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable
    ((rule.noRowAdj = true → ∀ i : Fin k, ¬ (c₁ i = true ∧ c₂ i = true)) ∧
     (rule.noDiagAdj = true → ∀ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
       ¬ (c₁ i = true ∧ c₂ j = true))))

/-- The transition relation on `ValidColumn k r rule`. -/
def ValidColStep (k r : ℕ) (rule : TwoNotTouchRule) (c₁ c₂ : ValidColumn k r rule) : Prop :=
  ColCompat rule c₁.1 c₂.1

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ValidColStep`. -/
theorem validColStep_def (k r : ℕ) (rule : TwoNotTouchRule) (c₁ c₂ : ValidColumn k r rule) :
    ValidColStep k r rule c₁ c₂ = ColCompat rule c₁.1 c₂.1 := rfl

@[simp, grind =]
theorem validColStep_iff {k r : ℕ} {rule : TwoNotTouchRule} {c₁ c₂ : ValidColumn k r rule} :
    ValidColStep k r rule c₁ c₂ ↔ ColCompat rule c₁.1 c₂.1 := Iff.rfl

instance instDecidableValidColStep (k r : ℕ) (rule : TwoNotTouchRule) :
    DecidableRel (ValidColStep k r rule) := fun c₁ c₂ ↦
  instDecidableColCompat rule c₁.1 c₂.1

/-- Predicate that a $k \times n$ $0$-$1$ matrix `M : Matrix (Fin k) (Fin n) Bool` is a valid
"2 Not Touch" matrix with column sum `r` and local restriction set `rule`. -/
def IsTwoNotTouchMatrix (k r : ℕ) (rule : TwoNotTouchRule) {n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) : Prop :=
  (∀ j : Fin n, IsValidColumn k r rule (fun i ↦ M i j)) ∧
  (∀ j : Fin n, ∀ hj : j.1 + 1 < n,
    ColCompat rule (fun i ↦ M i j) (fun i ↦ M i ⟨j.1 + 1, hj⟩))

/-- Definitional unfolding of `Papers.arxiv_2202_06234.IsTwoNotTouchMatrix`. -/
theorem isTwoNotTouchMatrix_def (k r : ℕ) (rule : TwoNotTouchRule) {n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) :
    IsTwoNotTouchMatrix k r rule M =
      ((∀ j : Fin n, IsValidColumn k r rule (fun i ↦ M i j)) ∧
       (∀ j : Fin n, ∀ hj : j.1 + 1 < n,
         ColCompat rule (fun i ↦ M i j) (fun i ↦ M i ⟨j.1 + 1, hj⟩))) := rfl

@[simp, grind =]
theorem isTwoNotTouchMatrix_iff {k r n : ℕ} {rule : TwoNotTouchRule}
    {M : Matrix (Fin k) (Fin n) Bool} :
    IsTwoNotTouchMatrix k r rule M ↔
      (∀ j : Fin n, IsValidColumn k r rule (fun i ↦ M i j)) ∧
      (∀ j : Fin n, ∀ hj : j.1 + 1 < n,
        ColCompat rule (fun i ↦ M i j) (fun i ↦ M i ⟨j.1 + 1, hj⟩)) := Iff.rfl

instance instDecidableIsTwoNotTouchMatrix (k r n : ℕ) (rule : TwoNotTouchRule)
    (M : Matrix (Fin k) (Fin n) Bool) : Decidable (IsTwoNotTouchMatrix k r rule M) :=
  inferInstanceAs (Decidable
    ((∀ j : Fin n, IsValidColumn k r rule (fun i ↦ M i j)) ∧
     (∀ j : Fin n, ∀ hj : j.1 + 1 < n,
       ColCompat rule (fun i ↦ M i j) (fun i ↦ M i ⟨j.1 + 1, hj⟩))))

/-- The finite type of valid $k \times n$ "2 Not Touch" $0$-$1$ matrices with column sum `r` and
local restrictions `rule`. -/
def TwoNotTouchMatrix (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) : Type :=
  { M : Matrix (Fin k) (Fin n) Bool // IsTwoNotTouchMatrix k r rule M }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.TwoNotTouchMatrix`. -/
theorem twoNotTouchMatrix_def (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) :
    TwoNotTouchMatrix k r rule n =
      { M : Matrix (Fin k) (Fin n) Bool // IsTwoNotTouchMatrix k r rule M } := rfl

instance instFintypeTwoNotTouchMatrix (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) :
    Fintype (TwoNotTouchMatrix k r rule n) :=
  Subtype.fintype (IsTwoNotTouchMatrix k r rule)

/-- The enumeration sequence $a_{k,r,S}(n)$ counting valid $k \times n$ "2 Not Touch" $0$-$1$
matrices with column sum `r` and restriction set `rule`. -/
def twoNotTouchCount (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) : ℕ :=
  Fintype.card (TwoNotTouchMatrix k r rule n)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.twoNotTouchCount`. -/
theorem twoNotTouchCount_def (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) :
    twoNotTouchCount k r rule n = Fintype.card (TwoNotTouchMatrix k r rule n) := rfl

/-- Canonical bijection between valid $k \times (n + 1)$ "2 Not Touch" matrices and length-`n`
open paths in the column-transition automaton `ValidColStep k r rule`. -/
def twoNotTouchEquivOpenPath (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) :
    TwoNotTouchMatrix k r rule (n + 1) ≃ OpenStatePath (ValidColStep k r rule) n where
  toFun M :=
    ⟨fun j ↦ ⟨fun i ↦ M.1 i j, M.2.1 j⟩, fun t ↦ by
      have ht : t.castSucc.1 + 1 < n + 1 := by simp [Fin.val_castSucc]
      have hcompat := M.2.2 t.castSucc ht
      have hsucc : (⟨t.castSucc.1 + 1, ht⟩ : Fin (n + 1)) = t.succ := Fin.ext rfl
      rw [hsucc] at hcompat
      exact hcompat⟩
  invFun p :=
    ⟨Matrix.of fun i j ↦ (p.1 j).1 i,
      ⟨fun j ↦ (p.1 j).2, fun j hj ↦ by
        let t : Fin n := ⟨j.1, by omega⟩
        have ht := p.2 t
        have h1 : t.castSucc = j := Fin.ext rfl
        have h2 : t.succ = ⟨j.1 + 1, hj⟩ := Fin.ext rfl
        rw [validColStep_iff, h1, h2] at ht
        exact ht⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    rfl
  right_inv p := by
    apply Subtype.ext
    funext j
    exact Subtype.ext rfl

/-- For every `n : ℕ`, `twoNotTouchCount k r rule (n + 1)` equals the sum of length-`n` walk counts
in the column-transition matrix over any commutative ring `R`. -/
theorem twoNotTouchCount_succ_eq_sum_walkCount {R : Type*} [CommRing R]
    (k r : ℕ) (rule : TwoNotTouchRule) (n : ℕ) :
    (twoNotTouchCount k r rule (n + 1) : R) =
      ∑ s : ValidColumn k r rule,
        walkCount (adjMatrixOfRel (ValidColStep k r rule) R) (fun _ ↦ 1) n s := by
  rw [twoNotTouchCount_def, Fintype.card_congr (twoNotTouchEquivOpenPath k r rule n),
    card_openStatePath_eq_sum_walkCount]

end GeneralTwoNotTouch

end

end Papers.arxiv_2202_06234
