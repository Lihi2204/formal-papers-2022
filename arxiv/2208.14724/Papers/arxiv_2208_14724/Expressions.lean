module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2208_14724.Series

import Mathlib.Tactic.FinCases

/-!
# Monadic Expressions, Nullability, and Associated Formal Series

This module formalizes Section 3 (Monadic Expressions) of Attou, Mignot, Miklarz, and Nicart,
*Monadic Expressions and their Derivatives* (`arXiv:2208.14724`, `main.tex:344-483`):

* Definition 1 (`MonadicExpr`, `main.tex:355-364`): inductive syntax of `M`-monadic expressions
  over an alphabet `A`, including arbitrary `n`-ary operators `f : (Fin n → M PUnit) → M PUnit`.
* Example 4 (`extDist`, `ex:def extdist`, `main.tex:368-371`):
  `ExtDist(x₁, x₂, x₃) = max(x₁, x₂, x₃) - min(x₁, x₂, x₃)` on `ℕ³ → ℕ`.
* Definition 2 (`MonadicExpr.starNull`, `main.tex:378-395`): nullability value for a starred
  semiring `M PUnit`.
* Definition 3 (`MonadicExpr.partNull`, `def partial nullability`, `main.tex:399-422`) and proper
  expressions (`MonadicExpr.IsProper`, `ProperExpr`, `ProperExpr.null`, `main.tex:424-425`).
* Definition 4 (`MonadicExpr.series`, `ProperExpr.weight`, `def series`, `main.tex:427-465`).
* Proposition 1 (`ProperExpr.null_eq_weight_nil`, `main.tex:472-479`):
  `Null(E) = weight_ε(E)` for every proper `M`-monadic expression `E`.
* Semiring quotient `SeriesExpr M A` identifying proper expressions with equal associated series
  (`main.tex:463`).
-/

public section

namespace Papers.arxiv_2208_14724

universe u

/-! ## Definition 1: `M`-Monadic Expressions (`main.tex:355-364`) -/

/-- An `M`-monadic expression over an alphabet `A` (Definition 1, `main.tex:355-364`). -/
inductive MonadicExpr (M : Type u → Type u) (A : Type u) : Type u where
  /-- Single alphabet symbol `a ∈ A`. -/
  | char (a : A) : MonadicExpr M A
  /-- Empty-word expression `ε`. -/
  | eps : MonadicExpr M A
  /-- Empty expression `∅`. -/
  | empty : MonadicExpr M A
  /-- Sum `E₁ + E₂`. -/
  | add (e₁ e₂ : MonadicExpr M A) : MonadicExpr M A
  /-- Concatenation `E₁ · E₂`. -/
  | mul (e₁ e₂ : MonadicExpr M A) : MonadicExpr M A
  /-- Kleene star `E₁*`. -/
  | star (e : MonadicExpr M A) : MonadicExpr M A
  /-- Left scalar action `α ⊙ E₁` for `α ∈ M(1)`. -/
  | lsmul (α : M PUnit.{u + 1}) (e : MonadicExpr M A) : MonadicExpr M A
  /-- Right scalar action `E₁ ⊙ α` for `α ∈ M(1)`. -/
  | rsmul (e : MonadicExpr M A) (α : M PUnit.{u + 1}) : MonadicExpr M A
  /-- Application of an `n`-ary function `f : (M(1))ⁿ → M(1)` to `n` subexpressions. -/
  | func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
      (args : Fin n → MonadicExpr M A) : MonadicExpr M A

/-- Example 4 (`ex:def extdist`, `main.tex:368-371`):
`ExtDist(x₁, x₂, x₃) = max(x₁, x₂, x₃) - min(x₁, x₂, x₃)` on `ℕ³ → ℕ`. -/
def extDist (x : Fin 3 → ℕ) : ℕ :=
  max (x 0) (max (x 1) (x 2)) - min (x 0) (min (x 1) (x 2))

theorem extDist_apply (a b c : ℕ) :
    extDist ![a, b, c] = max a (max b c) - min a (min b c) := by rfl

theorem extDist_eq (x : Fin 3 → ℕ) :
    extDist x = max (x 0) (max (x 1) (x 2)) - min (x 0) (min (x 1) (x 2)) := by rfl

namespace MonadicExpr

variable {M : Type u → Type u} {A : Type u}

/-! ## Definition 2: Nullability in a Starred Semiring (`main.tex:378-395`) -/

/-- Nullability value `Null(E)` of an `M`-monadic expression when `M(1)` is a starred semiring
(Definition 2, `main.tex:378-395`). -/
def starNull [StarredSemiring (M PUnit.{u + 1})] : MonadicExpr M A → M PUnit.{u + 1}
  | .char _ => 0
  | .eps => 1
  | .empty => 0
  | .add e₁ e₂ => starNull e₁ + starNull e₂
  | .mul e₁ e₂ => starNull e₁ * starNull e₂
  | .star e => StarredSemiring.kstar (starNull e)
  | .lsmul α e => α * starNull e
  | .rsmul e α => starNull e * α
  | .func f args => f (fun i ↦ starNull (args i))

@[simp]
theorem starNull_char [StarredSemiring (M PUnit.{u + 1})] (a : A) :
    starNull (M := M) (.char a) = 0 := by rfl

@[simp]
theorem starNull_eps [StarredSemiring (M PUnit.{u + 1})] :
    starNull (M := M) (A := A) .eps = 1 := by rfl

@[simp]
theorem starNull_empty [StarredSemiring (M PUnit.{u + 1})] :
    starNull (M := M) (A := A) .empty = 0 := by rfl

@[simp]
theorem starNull_add [StarredSemiring (M PUnit.{u + 1})] (e₁ e₂ : MonadicExpr M A) :
    starNull (.add e₁ e₂) = starNull e₁ + starNull e₂ := by rfl

@[simp]
theorem starNull_mul [StarredSemiring (M PUnit.{u + 1})] (e₁ e₂ : MonadicExpr M A) :
    starNull (.mul e₁ e₂) = starNull e₁ * starNull e₂ := by rfl

@[simp]
theorem starNull_star [StarredSemiring (M PUnit.{u + 1})] (e : MonadicExpr M A) :
    starNull (.star e) = StarredSemiring.kstar (starNull e) := by rfl

@[simp]
theorem starNull_lsmul [StarredSemiring (M PUnit.{u + 1})] (α : M PUnit.{u + 1})
    (e : MonadicExpr M A) : starNull (.lsmul α e) = α * starNull e := by rfl

@[simp]
theorem starNull_rsmul [StarredSemiring (M PUnit.{u + 1})] (e : MonadicExpr M A)
    (α : M PUnit.{u + 1}) : starNull (.rsmul e α) = starNull e * α := by rfl

@[simp]
theorem starNull_func [StarredSemiring (M PUnit.{u + 1})] {n : ℕ}
    (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1}) (args : Fin n → MonadicExpr M A) :
    starNull (.func f args) = f (fun i ↦ starNull (args i)) := by rfl

/-! ## Definition 3: Partial Nullability and Proper Expressions (`main.tex:399-425`) -/

section Semiring

variable [Semiring (M PUnit.{u + 1})]

/-- Partial nullability value `PartNull(E) ∈ Option (M(1))` (Definition 3,
`def partial nullability`, `main.tex:399-422`). -/
noncomputable def partNull : MonadicExpr M A → Option (M PUnit.{u + 1})
  | .eps => some 1
  | .empty => some 0
  | .char _ => some 0
  | .add e₁ e₂ =>
      liftN (M := Option) (fun v : Fin 2 → M PUnit.{u + 1} ↦ v 0 + v 1)
        ![partNull e₁, partNull e₂]
  | .mul e₁ e₂ =>
      liftN (M := Option) (fun v : Fin 2 → M PUnit.{u + 1} ↦ v 0 * v 1)
        ![partNull e₁, partNull e₂]
  | .star e => by
      classical exact if partNull e = some 0 then some 1 else none
  | .lsmul α e => (fun x ↦ α * x) <$> partNull e
  | .rsmul e α => (fun x ↦ x * α) <$> partNull e
  | .func f args => liftN (M := Option) f (fun i ↦ partNull (args i))

@[simp]
theorem partNull_eps : partNull (M := M) (A := A) .eps = some 1 := by rfl

@[simp]
theorem partNull_empty : partNull (M := M) (A := A) .empty = some 0 := by rfl

@[simp]
theorem partNull_char (a : A) : partNull (M := M) (.char a) = some 0 := by rfl

theorem partNull_add (e₁ e₂ : MonadicExpr M A) :
    partNull (.add e₁ e₂) =
      liftN (M := Option) (fun v : Fin 2 → M PUnit.{u + 1} ↦ v 0 + v 1)
        ![partNull e₁, partNull e₂] := by rfl

theorem partNull_mul (e₁ e₂ : MonadicExpr M A) :
    partNull (.mul e₁ e₂) =
      liftN (M := Option) (fun v : Fin 2 → M PUnit.{u + 1} ↦ v 0 * v 1)
        ![partNull e₁, partNull e₂] := by rfl

theorem partNull_star (e : MonadicExpr M A) :
    partNull (.star e) = (by classical exact if partNull e = some 0 then some 1 else none) := by
  rfl

theorem partNull_lsmul (α : M PUnit.{u + 1}) (e : MonadicExpr M A) :
    partNull (.lsmul α e) = (fun x ↦ α * x) <$> partNull e := by rfl

theorem partNull_rsmul (e : MonadicExpr M A) (α : M PUnit.{u + 1}) :
    partNull (.rsmul e α) = (fun x ↦ x * α) <$> partNull e := by rfl

theorem partNull_func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → MonadicExpr M A) :
    partNull (.func f args) = liftN (M := Option) f (fun i ↦ partNull (args i)) := by rfl

/-- An `M`-monadic expression `E` is *proper* if `PartNull(E) ≠ Nothing` (`main.tex:424`). -/
def IsProper (e : MonadicExpr M A) : Prop :=
  (partNull e).isSome = true

theorem isProper_iff_exists_partNull (e : MonadicExpr M A) :
    e.IsProper ↔ ∃ v, partNull e = some v := by
  unfold IsProper
  exact Option.isSome_iff_exists

theorem isProper_eps : (MonadicExpr.eps : MonadicExpr M A).IsProper := by
  simp [IsProper]

theorem isProper_empty : (MonadicExpr.empty : MonadicExpr M A).IsProper := by
  simp [IsProper]

theorem isProper_char (a : A) : (MonadicExpr.char a : MonadicExpr M A).IsProper := by
  simp [IsProper]

theorem isProper_add_iff (e₁ e₂ : MonadicExpr M A) :
    (MonadicExpr.add e₁ e₂).IsProper ↔ e₁.IsProper ∧ e₂.IsProper := by
  unfold IsProper
  rw [partNull_add, liftN_option_isSome_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h₁, h₂⟩ i
    fin_cases i
    · exact h₁
    · exact h₂

theorem isProper_mul_iff (e₁ e₂ : MonadicExpr M A) :
    (MonadicExpr.mul e₁ e₂).IsProper ↔ e₁.IsProper ∧ e₂.IsProper := by
  unfold IsProper
  rw [partNull_mul, liftN_option_isSome_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h₁, h₂⟩ i
    fin_cases i
    · exact h₁
    · exact h₂

theorem isProper_star_iff (e : MonadicExpr M A) :
    (MonadicExpr.star e).IsProper ↔ partNull e = some 0 := by
  classical
  unfold IsProper
  rw [partNull_star]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem isProper_lsmul_iff (α : M PUnit.{u + 1}) (e : MonadicExpr M A) :
    (MonadicExpr.lsmul α e).IsProper ↔ e.IsProper := by
  unfold IsProper
  rw [partNull_lsmul]
  cases partNull e <;> rfl

theorem isProper_rsmul_iff (e : MonadicExpr M A) (α : M PUnit.{u + 1}) :
    (MonadicExpr.rsmul e α).IsProper ↔ e.IsProper := by
  unfold IsProper
  rw [partNull_rsmul]
  cases partNull e <;> rfl

theorem isProper_func_iff {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → MonadicExpr M A) :
    (MonadicExpr.func f args).IsProper ↔ ∀ i, (args i).IsProper := by
  unfold IsProper
  rw [partNull_func, liftN_option_isSome_iff]

/-! ## Definition 4: Associated Formal Series (`main.tex:427-458`) -/

/-- Formal series `S(E)` associated with an `M`-monadic expression `E`
(Definition 4, `def series`, `main.tex:427-458`). -/
noncomputable def series : MonadicExpr M A → FormalSeries A (M PUnit.{u + 1})
  | .eps => 1
  | .empty => 0
  | .char a => FormalSeries.char a
  | .add e₁ e₂ => series e₁ + series e₂
  | .mul e₁ e₂ => series e₁ * series e₂
  | .star e => FormalSeries.star (series e)
  | .lsmul α e => FormalSeries.lsmul α (series e)
  | .rsmul e α => FormalSeries.rsmul (series e) α
  | .func f args => FormalSeries.applyOp f (fun i ↦ series (args i))

@[simp]
theorem series_eps : series (M := M) (A := A) .eps = 1 := by rfl

@[simp]
theorem series_empty : series (M := M) (A := A) .empty = 0 := by rfl

@[simp]
theorem series_char (a : A) : series (M := M) (.char a) = FormalSeries.char a := by rfl

@[simp]
theorem series_add (e₁ e₂ : MonadicExpr M A) :
    series (.add e₁ e₂) = series e₁ + series e₂ := by rfl

@[simp]
theorem series_mul (e₁ e₂ : MonadicExpr M A) :
    series (.mul e₁ e₂) = series e₁ * series e₂ := by rfl

@[simp]
theorem series_star (e : MonadicExpr M A) :
    series (.star e) = FormalSeries.star (series e) := by rfl

@[simp]
theorem series_lsmul (α : M PUnit.{u + 1}) (e : MonadicExpr M A) :
    series (.lsmul α e) = FormalSeries.lsmul α (series e) := by rfl

@[simp]
theorem series_rsmul (e : MonadicExpr M A) (α : M PUnit.{u + 1}) :
    series (.rsmul e α) = FormalSeries.rsmul (series e) α := by rfl

@[simp]
theorem series_func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → MonadicExpr M A) :
    series (.func f args) = FormalSeries.applyOp f (fun i ↦ series (args i)) := by rfl

/-- Auxiliary form of Proposition 1 on raw `MonadicExpr`: whenever `partNull e = some v`,
`v = (series e).coeff []`. -/
theorem partNull_eq_some_series_nil (e : MonadicExpr M A) {v : M PUnit.{u + 1}}
    (hv : partNull e = some v) : v = (series e).coeff [] := by
  induction e generalizing v with
  | eps =>
    simp only [partNull_eps, Option.some.injEq] at hv
    simp [hv]
  | empty =>
    simp only [partNull_empty, Option.some.injEq] at hv
    simp [hv]
  | char a =>
    simp only [partNull_char, Option.some.injEq] at hv
    simp [hv]
  | add e₁ e₂ ih₁ ih₂ =>
    have hprop : (MonadicExpr.add e₁ e₂).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    obtain ⟨h₁, h₂⟩ := (isProper_add_iff e₁ e₂).mp hprop
    obtain ⟨v₁, hv₁⟩ := (isProper_iff_exists_partNull e₁).mp h₁
    obtain ⟨v₂, hv₂⟩ := (isProper_iff_exists_partNull e₂).mp h₂
    rw [partNull_add] at hv
    have hms : (![partNull e₁, partNull e₂] : Fin 2 → Option (M PUnit.{u + 1})) =
        fun i ↦ some (![v₁, v₂] i) := by
      funext i; fin_cases i <;> simp [hv₁, hv₂]
    rw [hms, liftN_option_some, Option.some.injEq] at hv
    simp only [series_add, FormalSeries.add_coeff, ← ih₁ hv₁, ← ih₂ hv₂]
    exact hv.symm
  | mul e₁ e₂ ih₁ ih₂ =>
    have hprop : (MonadicExpr.mul e₁ e₂).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    obtain ⟨h₁, h₂⟩ := (isProper_mul_iff e₁ e₂).mp hprop
    obtain ⟨v₁, hv₁⟩ := (isProper_iff_exists_partNull e₁).mp h₁
    obtain ⟨v₂, hv₂⟩ := (isProper_iff_exists_partNull e₂).mp h₂
    rw [partNull_mul] at hv
    have hms : (![partNull e₁, partNull e₂] : Fin 2 → Option (M PUnit.{u + 1})) =
        fun i ↦ some (![v₁, v₂] i) := by
      funext i; fin_cases i <;> simp [hv₁, hv₂]
    rw [hms, liftN_option_some, Option.some.injEq] at hv
    simp only [series_mul, FormalSeries.mul_coeff_nil, ← ih₁ hv₁, ← ih₂ hv₂]
    exact hv.symm
  | star e ih =>
    have hprop : (MonadicExpr.star e).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    have he0 : partNull e = some 0 := (isProper_star_iff e).mp hprop
    rw [partNull_star] at hv
    simp only [he0, ↓reduceIte, Option.some.injEq] at hv
    simp [hv]
  | lsmul α e ih =>
    have hprop : (MonadicExpr.lsmul α e).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    obtain ⟨v₁, hv₁⟩ := (isProper_iff_exists_partNull e).mp ((isProper_lsmul_iff α e).mp hprop)
    rw [partNull_lsmul, hv₁] at hv
    change some (α * v₁) = some v at hv
    rw [Option.some.injEq] at hv
    simp only [series_lsmul, FormalSeries.lsmul_coeff, ← ih hv₁, hv]
  | rsmul e α ih =>
    have hprop : (MonadicExpr.rsmul e α).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    obtain ⟨v₁, hv₁⟩ := (isProper_iff_exists_partNull e).mp ((isProper_rsmul_iff e α).mp hprop)
    rw [partNull_rsmul, hv₁] at hv
    change some (v₁ * α) = some v at hv
    rw [Option.some.injEq] at hv
    simp only [series_rsmul, FormalSeries.rsmul_coeff, ← ih hv₁, hv]
  | func f args ih =>
    have hprop : (MonadicExpr.func f args).IsProper :=
      (isProper_iff_exists_partNull _).mpr ⟨v, hv⟩
    have hargs : ∀ i, (partNull (args i)).isSome := (isProper_func_iff f args).mp hprop
    rw [partNull_func, liftN_option_eq_some f _ hargs, Option.some.injEq] at hv
    simp only [series_func, FormalSeries.applyOp_coeff]
    rw [← hv]
    congr 1
    funext i
    exact ih i (Option.some_get (hargs i)).symm

/-- Every starred subexpression of a proper expression denotes a proper formal series. -/
theorem series_isProper_of_star_isProper {e : MonadicExpr M A}
    (h : (MonadicExpr.star e).IsProper) : (series e).IsProper :=
  (FormalSeries.isProper_iff _).mpr
    (partNull_eq_some_series_nil e ((isProper_star_iff e).mp h)).symm

end Semiring

end MonadicExpr

/-! ## Proper Monadic Expressions and Proposition 1 (`main.tex:424-479`) -/

/-- A proper `M`-monadic expression over an alphabet `A` (`main.tex:424-425`). -/
@[ext]
structure ProperExpr (M : Type u → Type u) [Semiring (M PUnit.{u + 1})] (A : Type u) where
  /-- Underlying `M`-monadic expression. -/
  expr : MonadicExpr M A
  /-- Witness that `PartNull(expr) ≠ Nothing`. -/
  proper : expr.IsProper

namespace ProperExpr

variable {M : Type u → Type u} [Semiring (M PUnit.{u + 1})] {A : Type u}

/-- The nullability value `Null(E)` of a proper expression `E` (`main.tex:424-425`). -/
noncomputable def null (E : ProperExpr M A) : M PUnit.{u + 1} :=
  (MonadicExpr.partNull E.expr).get E.proper

theorem partNull_eq_some_null (E : ProperExpr M A) :
    MonadicExpr.partNull E.expr = some E.null :=
  (Option.some_get E.proper).symm

/-- The formal series `S(E)` associated with a proper expression `E` (Definition 4). -/
noncomputable def series (E : ProperExpr M A) : FormalSeries A (M PUnit.{u + 1}) :=
  MonadicExpr.series E.expr

theorem series_eq (E : ProperExpr M A) : E.series = MonadicExpr.series E.expr := by rfl

/-- The weight `weight_w(E) = S(E)(w)` associated with a word `w` by `E` (`main.tex:465`). -/
noncomputable def weight (w : List A) (E : ProperExpr M A) : M PUnit.{u + 1} :=
  E.series.coeff w

theorem weight_eq_series_coeff (w : List A) (E : ProperExpr M A) :
    weight w E = E.series.coeff w := by rfl

/-- **Proposition 1** (`main.tex:472-479`): For every proper `M`-monadic expression `E` over `A`,
`Null(E) = weight_ε(E)`. -/
theorem null_eq_weight_nil (E : ProperExpr M A) : E.null = weight [] E :=
  MonadicExpr.partNull_eq_some_series_nil E.expr E.partNull_eq_some_null

/-- In a starred semiring, `starNull` (Definition 2) agrees with `null` (Definition 3) on every
proper expression. -/
theorem starNull_eq_null {M : Type u → Type u} [StarredSemiring (M PUnit.{u + 1})] {A : Type u}
    (E : ProperExpr M A) : MonadicExpr.starNull E.expr = E.null := by
  cases E with | mk e h =>
  induction e with
  | eps =>
    change (1 : M PUnit.{u + 1}) = (some (1 : M PUnit.{u + 1})).get _
    rfl
  | empty =>
    change (0 : M PUnit.{u + 1}) = (some (0 : M PUnit.{u + 1})).get _
    rfl
  | char a =>
    change (0 : M PUnit.{u + 1}) = (some (0 : M PUnit.{u + 1})).get _
    rfl
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (MonadicExpr.isProper_add_iff e₁ e₂).mp h
    have hpn : MonadicExpr.partNull (.add e₁ e₂) =
        some ((⟨e₁, h₁⟩ : ProperExpr M A).null + (⟨e₂, h₂⟩ : ProperExpr M A).null) := by
      rw [MonadicExpr.partNull_add]
      have hms : (![MonadicExpr.partNull e₁, MonadicExpr.partNull e₂] :
          Fin 2 → Option (M PUnit.{u + 1})) =
          fun i ↦ some (![(⟨e₁, h₁⟩ : ProperExpr M A).null,
            (⟨e₂, h₂⟩ : ProperExpr M A).null] i) := by
        funext i; fin_cases i
        · exact (⟨e₁, h₁⟩ : ProperExpr M A).partNull_eq_some_null
        · exact (⟨e₂, h₂⟩ : ProperExpr M A).partNull_eq_some_null
      rw [hms, liftN_option_some]; rfl
    have hget : (⟨MonadicExpr.add e₁ e₂, h⟩ : ProperExpr M A).null =
        (⟨e₁, h₁⟩ : ProperExpr M A).null + (⟨e₂, h₂⟩ : ProperExpr M A).null := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, hpn]
    rw [MonadicExpr.starNull_add, ih₁ h₁, ih₂ h₂, hget]
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (MonadicExpr.isProper_mul_iff e₁ e₂).mp h
    have hpn : MonadicExpr.partNull (.mul e₁ e₂) =
        some ((⟨e₁, h₁⟩ : ProperExpr M A).null * (⟨e₂, h₂⟩ : ProperExpr M A).null) := by
      rw [MonadicExpr.partNull_mul]
      have hms : (![MonadicExpr.partNull e₁, MonadicExpr.partNull e₂] :
          Fin 2 → Option (M PUnit.{u + 1})) =
          fun i ↦ some (![(⟨e₁, h₁⟩ : ProperExpr M A).null,
            (⟨e₂, h₂⟩ : ProperExpr M A).null] i) := by
        funext i; fin_cases i
        · exact (⟨e₁, h₁⟩ : ProperExpr M A).partNull_eq_some_null
        · exact (⟨e₂, h₂⟩ : ProperExpr M A).partNull_eq_some_null
      rw [hms, liftN_option_some]; rfl
    have hget : (⟨MonadicExpr.mul e₁ e₂, h⟩ : ProperExpr M A).null =
        (⟨e₁, h₁⟩ : ProperExpr M A).null * (⟨e₂, h₂⟩ : ProperExpr M A).null := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, hpn]
    rw [MonadicExpr.starNull_mul, ih₁ h₁, ih₂ h₂, hget]
  | star e ih =>
    have he0 : MonadicExpr.partNull e = some 0 := (MonadicExpr.isProper_star_iff e).mp h
    have hprop : e.IsProper := (MonadicExpr.isProper_iff_exists_partNull e).mpr ⟨0, he0⟩
    have hnull0 : (⟨e, hprop⟩ : ProperExpr M A).null = 0 := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, he0]
    have hnull1 : (⟨MonadicExpr.star e, h⟩ : ProperExpr M A).null = 1 := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, MonadicExpr.partNull_star]
      simp [he0]
    rw [MonadicExpr.starNull_star, ih hprop, hnull0, StarredSemiring.kstar_zero, hnull1]
  | lsmul α e ih =>
    have h₁ : e.IsProper := (MonadicExpr.isProper_lsmul_iff α e).mp h
    have hget : (⟨MonadicExpr.lsmul α e, h⟩ : ProperExpr M A).null =
        α * (⟨e, h₁⟩ : ProperExpr M A).null := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, MonadicExpr.partNull_lsmul,
        (⟨e, h₁⟩ : ProperExpr M A).partNull_eq_some_null]
      rfl
    rw [MonadicExpr.starNull_lsmul, ih h₁, hget]
  | rsmul e α ih =>
    have h₁ : e.IsProper := (MonadicExpr.isProper_rsmul_iff e α).mp h
    have hget : (⟨MonadicExpr.rsmul e α, h⟩ : ProperExpr M A).null =
        (⟨e, h₁⟩ : ProperExpr M A).null * α := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, MonadicExpr.partNull_rsmul,
        (⟨e, h₁⟩ : ProperExpr M A).partNull_eq_some_null]
      rfl
    rw [MonadicExpr.starNull_rsmul, ih h₁, hget]
  | func f args ih =>
    have hargs : ∀ i, (args i).IsProper := (MonadicExpr.isProper_func_iff f args).mp h
    have hget : (⟨MonadicExpr.func f args, h⟩ : ProperExpr M A).null =
        f (fun i ↦ (⟨args i, hargs i⟩ : ProperExpr M A).null) := by
      apply Option.some.inj
      rw [← partNull_eq_some_null, MonadicExpr.partNull_func,
        liftN_option_eq_some f _ hargs]
      rfl
    rw [MonadicExpr.starNull_func, hget]
    congr 1; funext i; exact ih i (hargs i)

/-! ### Smart Constructors on `ProperExpr` -/

/-- Empty-word proper expression `ε`. -/
def eps : ProperExpr M A := ⟨.eps, MonadicExpr.isProper_eps⟩

/-- Empty proper expression `∅`. -/
def empty : ProperExpr M A := ⟨.empty, MonadicExpr.isProper_empty⟩

/-- Single-symbol proper expression `a`. -/
def char (a : A) : ProperExpr M A := ⟨.char a, MonadicExpr.isProper_char a⟩

/-- Sum `E₁ + E₂` of proper expressions. -/
def add (E₁ E₂ : ProperExpr M A) : ProperExpr M A :=
  ⟨.add E₁.expr E₂.expr, (MonadicExpr.isProper_add_iff _ _).mpr ⟨E₁.proper, E₂.proper⟩⟩

/-- Concatenation `E₁ · E₂` of proper expressions. -/
def mul (E₁ E₂ : ProperExpr M A) : ProperExpr M A :=
  ⟨.mul E₁.expr E₂.expr, (MonadicExpr.isProper_mul_iff _ _).mpr ⟨E₁.proper, E₂.proper⟩⟩

/-- Star `E*` of a proper expression whose nullability value is `0`. -/
def star (E : ProperExpr M A) (h0 : E.null = 0) : ProperExpr M A :=
  ⟨.star E.expr, (MonadicExpr.isProper_star_iff _).mpr (by rw [E.partNull_eq_some_null, h0])⟩

/-- Left scalar action `α ⊙ E` on a proper expression. -/
def lsmul (α : M PUnit.{u + 1}) (E : ProperExpr M A) : ProperExpr M A :=
  ⟨.lsmul α E.expr, (MonadicExpr.isProper_lsmul_iff _ _).mpr E.proper⟩

/-- Right scalar action `E ⊙ α` on a proper expression. -/
def rsmul (E : ProperExpr M A) (α : M PUnit.{u + 1}) : ProperExpr M A :=
  ⟨.rsmul E.expr α, (MonadicExpr.isProper_rsmul_iff _ _).mpr E.proper⟩

/-- Application of an `n`-ary function `f` to `n` proper expressions. -/
def func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → ProperExpr M A) : ProperExpr M A :=
  ⟨.func f (fun i ↦ (args i).expr),
    (MonadicExpr.isProper_func_iff _ _).mpr (fun i ↦ (args i).proper)⟩

@[simp]
theorem eps_expr : (eps : ProperExpr M A).expr = .eps := by rfl

@[simp]
theorem empty_expr : (empty : ProperExpr M A).expr = .empty := by rfl

@[simp]
theorem char_expr (a : A) : (char a : ProperExpr M A).expr = .char a := by rfl

@[simp]
theorem add_expr (E₁ E₂ : ProperExpr M A) : (add E₁ E₂).expr = .add E₁.expr E₂.expr := by rfl

@[simp]
theorem mul_expr (E₁ E₂ : ProperExpr M A) : (mul E₁ E₂).expr = .mul E₁.expr E₂.expr := by rfl

@[simp]
theorem star_expr (E : ProperExpr M A) (h0 : E.null = 0) : (star E h0).expr = .star E.expr := by rfl

@[simp]
theorem lsmul_expr (α : M PUnit.{u + 1}) (E : ProperExpr M A) :
    (lsmul α E).expr = .lsmul α E.expr := by rfl

@[simp]
theorem rsmul_expr (E : ProperExpr M A) (α : M PUnit.{u + 1}) :
    (rsmul E α).expr = .rsmul E.expr α := by rfl

@[simp]
theorem func_expr {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → ProperExpr M A) :
    (func f args).expr = .func f (fun i ↦ (args i).expr) := by rfl

@[simp]
theorem series_eps : (eps : ProperExpr M A).series = 1 := by rfl

@[simp]
theorem series_empty : (empty : ProperExpr M A).series = 0 := by rfl

@[simp]
theorem series_char (a : A) : (char a : ProperExpr M A).series = FormalSeries.char a := by rfl

@[simp]
theorem series_add (E₁ E₂ : ProperExpr M A) : (add E₁ E₂).series = E₁.series + E₂.series := by rfl

@[simp]
theorem series_mul (E₁ E₂ : ProperExpr M A) : (mul E₁ E₂).series = E₁.series * E₂.series := by rfl

@[simp]
theorem series_star (E : ProperExpr M A) (h0 : E.null = 0) :
    (star E h0).series = FormalSeries.star E.series := by rfl

@[simp]
theorem series_lsmul (α : M PUnit.{u + 1}) (E : ProperExpr M A) :
    (lsmul α E).series = FormalSeries.lsmul α E.series := by rfl

@[simp]
theorem series_rsmul (E : ProperExpr M A) (α : M PUnit.{u + 1}) :
    (rsmul E α).series = FormalSeries.rsmul E.series α := by rfl

@[simp]
theorem series_func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → ProperExpr M A) :
    (func f args).series = FormalSeries.applyOp f (fun i ↦ (args i).series) := by rfl

@[simp]
theorem weight_eps (w : List A) :
    weight w (eps (M := M) (A := A)) = if w = [] then 1 else 0 :=
  FormalSeries.one_coeff w

@[simp]
theorem weight_empty (w : List A) : weight w (empty (M := M) (A := A)) = 0 :=
  FormalSeries.zero_coeff w

theorem weight_char_cons (a b : A) (w : List A) :
    weight (a :: w) (char b : ProperExpr M A) =
      by classical exact if a = b ∧ w = [] then 1 else 0 :=
  FormalSeries.char_coeff_cons a b w

@[simp]
theorem weight_add (w : List A) (E₁ E₂ : ProperExpr M A) :
    weight w (add E₁ E₂) = weight w E₁ + weight w E₂ :=
  FormalSeries.add_coeff E₁.series E₂.series w

theorem weight_mul (w : List A) (E₁ E₂ : ProperExpr M A) :
    weight w (mul E₁ E₂) =
      ∑ i ∈ Finset.range (w.length + 1), weight (w.take i) E₁ * weight (w.drop i) E₂ :=
  FormalSeries.mul_coeff E₁.series E₂.series w

@[simp]
theorem weight_lsmul (w : List A) (α : M PUnit.{u + 1}) (E : ProperExpr M A) :
    weight w (lsmul α E) = α * weight w E :=
  FormalSeries.lsmul_coeff α E.series w

@[simp]
theorem weight_rsmul (w : List A) (E : ProperExpr M A) (α : M PUnit.{u + 1}) :
    weight w (rsmul E α) = weight w E * α :=
  FormalSeries.rsmul_coeff E.series α w

@[simp]
theorem weight_func {n : ℕ} (w : List A) (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → ProperExpr M A) :
    weight w (func f args) = f (fun i ↦ weight w (args i)) :=
  FormalSeries.applyOp_coeff f (fun i ↦ (args i).series) w

@[simp]
theorem null_eps : (eps (M := M) (A := A)).null = 1 := by
  rw [null_eq_weight_nil]; simp

@[simp]
theorem null_empty : (empty (M := M) (A := A)).null = 0 := by
  rw [null_eq_weight_nil]; simp

@[simp]
theorem null_char (a : A) : (char a : ProperExpr M A).null = 0 := by
  rw [null_eq_weight_nil]; exact FormalSeries.char_coeff_nil a

@[simp]
theorem null_add (E₁ E₂ : ProperExpr M A) : (add E₁ E₂).null = E₁.null + E₂.null := by
  simp only [null_eq_weight_nil, weight_add]

@[simp]
theorem null_mul (E₁ E₂ : ProperExpr M A) : (mul E₁ E₂).null = E₁.null * E₂.null := by
  simp only [null_eq_weight_nil, weight, series_mul, FormalSeries.mul_coeff_nil]

@[simp]
theorem null_star (E : ProperExpr M A) (h0 : E.null = 0) : (star E h0).null = 1 := by
  simp only [null_eq_weight_nil, weight, series_star E h0, FormalSeries.star_coeff_nil]

@[simp]
theorem null_lsmul (α : M PUnit.{u + 1}) (E : ProperExpr M A) :
    (lsmul α E).null = α * E.null := by
  simp only [null_eq_weight_nil, weight_lsmul _ α E]

@[simp]
theorem null_rsmul (E : ProperExpr M A) (α : M PUnit.{u + 1}) :
    (rsmul E α).null = E.null * α := by
  simp only [null_eq_weight_nil, weight_rsmul _ E α]

@[simp]
theorem null_func {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (args : Fin n → ProperExpr M A) :
    (func f args).null = f (fun i ↦ (args i).null) := by
  simp only [null_eq_weight_nil, weight_func]

/-- Properness-preserving fold summing a list of proper expressions. -/
def sumList : List (ProperExpr M A) → ProperExpr M A
  | [] => empty
  | E :: Es => add E (sumList Es)

@[simp]
theorem sumList_nil : sumList (M := M) (A := A) [] = empty := by rfl

@[simp]
theorem sumList_cons (E : ProperExpr M A) (Es : List (ProperExpr M A)) :
    sumList (E :: Es) = add E (sumList Es) := by rfl

@[simp]
theorem weight_sumList (w : List A) (Es : List (ProperExpr M A)) :
    weight w (sumList Es) = (Es.map (weight w)).sum := by
  induction Es with
  | nil => simp [sumList]
  | cons E Es ih => simp [sumList, ih]

end ProperExpr

/-! ## Series-Equivalence Quotient Semiring (`main.tex:463`) -/

/-- Setoid on proper expressions identifying two expressions when they denote the same formal
series (`main.tex:463`). -/
def seriesSetoid (M : Type u → Type u) [Semiring (M PUnit.{u + 1})] (A : Type u) :
    Setoid (ProperExpr M A) where
  r E₁ E₂ := E₁.series = E₂.series
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of proper `M`-monadic expressions by series equivalence (`main.tex:463`). -/
abbrev SeriesExpr (M : Type u → Type u) [Semiring (M PUnit.{u + 1})] (A : Type u) : Type u :=
  Quotient (seriesSetoid M A)

namespace SeriesExpr

variable {M : Type u → Type u} [Semiring (M PUnit.{u + 1})] {A : Type u}

/-- Canonical projection from `ProperExpr` to `SeriesExpr`. -/
@[expose]
def mk (E : ProperExpr M A) : SeriesExpr M A := Quotient.mk (seriesSetoid M A) E

/-- Formal series denoted by a series-equivalence class of expressions. -/
noncomputable def series : SeriesExpr M A → FormalSeries A (M PUnit.{u + 1}) :=
  Quotient.lift ProperExpr.series fun _ _ h ↦ h

@[simp]
theorem series_mk (E : ProperExpr M A) : series (mk E) = E.series := by rfl

theorem series_injective : Function.Injective (series (M := M) (A := A)) := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun E₁ E₂ h ↦ Quotient.sound h) h

instance : Zero (SeriesExpr M A) where zero := mk ProperExpr.empty
instance : One (SeriesExpr M A) where one := mk ProperExpr.eps
instance : Add (SeriesExpr M A) where
  add := Quotient.lift₂ (fun E₁ E₂ ↦ mk (ProperExpr.add E₁ E₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (by
      change ProperExpr.series (ProperExpr.add _ _) = ProperExpr.series (ProperExpr.add _ _)
      rw [ProperExpr.series_add, ProperExpr.series_add, h₁, h₂])
instance : Mul (SeriesExpr M A) where
  mul := Quotient.lift₂ (fun E₁ E₂ ↦ mk (ProperExpr.mul E₁ E₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (by
      change ProperExpr.series (ProperExpr.mul _ _) = ProperExpr.series (ProperExpr.mul _ _)
      rw [ProperExpr.series_mul, ProperExpr.series_mul, h₁, h₂])

@[simp]
theorem series_zero : (0 : SeriesExpr M A).series = 0 := by rfl

@[simp]
theorem series_one : (1 : SeriesExpr M A).series = 1 := by rfl

@[simp]
theorem series_add (x y : SeriesExpr M A) : (x + y).series = x.series + y.series :=
  Quotient.inductionOn₂ x y fun _ _ ↦ by rfl

@[simp]
theorem series_mul (x y : SeriesExpr M A) : (x * y).series = x.series * y.series :=
  Quotient.inductionOn₂ x y fun _ _ ↦ by rfl

/-- Semiring structure on `SeriesExpr M A` (`main.tex:463`), transferred along the injective
embedding `series : SeriesExpr M A → FormalSeries A (M PUnit)`. -/
instance : Semiring (SeriesExpr M A) where
  add := (· + ·)
  add_assoc a b c := series_injective (by simp [add_assoc])
  zero := 0
  zero_add a := series_injective (by simp)
  add_zero a := series_injective (by simp)
  add_comm a b := series_injective (by simp [add_comm])
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc a b c := series_injective (by simp [mul_assoc])
  one := 1
  one_mul a := series_injective (by simp)
  mul_one a := series_injective (by simp)
  left_distrib a b c := series_injective (by simp [mul_add])
  right_distrib a b c := series_injective (by simp [add_mul])
  zero_mul a := series_injective (by simp)
  mul_zero a := series_injective (by simp)

end SeriesExpr

end Papers.arxiv_2208_14724
