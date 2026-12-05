module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saikat Panja and Sachchidanand Prasad, "The image of polynomials and Waring type problems on
upper triangular matrix algebras", arXiv:2206.08827, https://arxiv.org/abs/2206.08827, Journal of
Algebra (2023), DOI https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_08827.Prelim
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Multi-Index $p$-Inductive Polynomials and Upper-Triangular Product Formulas

Formalization of the multi-index $p$-inductive polynomial calculus and matrix-product expansions
from `Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on upper
triangular matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), strictly
inside `namespace Papers.arxiv_2206_08827`:

1. Strictly increasing index chains (`strictChains`) and inductive head-splitting.
2. Word-level multi-index polynomials (`wordMipPoly`), jump-position expansion
   (`wordMipPoly_eq_sum`), and generalized $m \times m$ product formula
   (`list_prod_map_apply_of_lt`).
3. Multi-index $p$-inductive polynomials (`mipPoly`), weight-`r` components (`polyWeightEntry`),
   linearity lemmas, diagonal extraction (`lift_apply_diag`), and polynomial entry expansion
   (`lift_apply_eq_sum_polyWeightEntry`).
4. Superdiagonal test tuples (`superdiagTuple`), corner extraction, identity vanishing of `mipPoly`,
   filtration containment, leading superdiagonal formula, and order nonvanishing witnesses.

## Main declarations

- `Papers.arxiv_2206_08827.strictChains`, `Papers.arxiv_2206_08827.wordMipPoly`,
  `Papers.arxiv_2206_08827.wordMipPoly_eq_sum`, `Papers.arxiv_2206_08827.wordWeightEntry`,
  `Papers.arxiv_2206_08827.list_prod_map_apply_of_lt`,
  `Papers.arxiv_2206_08827.list_prod_map_apply_diag`
- `Papers.arxiv_2206_08827.mipPoly`, `Papers.arxiv_2206_08827.polyWeightEntry`,
  `Papers.arxiv_2206_08827.lift_apply_diag`,
  `Papers.arxiv_2206_08827.lift_apply_eq_sum_polyWeightEntry`
- `Papers.arxiv_2206_08827.superdiagTuple`,
  `Papers.arxiv_2206_08827.lift_superdiagTuple_corner`,
  `Papers.arxiv_2206_08827.mipPoly_eq_zero_of_satisfiesPoly`,
  `Papers.arxiv_2206_08827.lift_mem_upperTriangularFilter_of_satisfiesPoly`,
  `Papers.arxiv_2206_08827.lift_apply_add_eq_sum_mipPoly_of_satisfiesPoly`,
  `Papers.arxiv_2206_08827.exists_eval_mipPoly_ne_zero_of_hasPolyOrder`

## Source correspondence

- `sec_poly_and_power.tex` (`\label{eq:step-1}`, linearity lemma):
  `wordMipPoly_eq_sum`, `wordWeightEntry_eq_sum_jumpPositions`, `list_prod_map_apply_of_lt`,
  `polyWeightEntry_add`, `polyWeightEntry_smul`, `lift_apply_eq_sum_polyWeightEntry`.

## Formalization Notes

None in the general multi-index calculus (see `MultiIndexFour.lean` for display typos in the
concrete worked examples).
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. Strictly increasing index chains -/

section StrictChains

/-- The finite set of strictly increasing chains `η : Fin (r + 1) → Fin m` from `α` to `β`. -/
def strictChains (m : ℕ) (α β : Fin m) (r : ℕ) : Finset (Fin (r + 1) → Fin m) :=
  Finset.univ.filter fun η ↦
    (∀ t : Fin r, η t.castSucc < η t.succ) ∧ η 0 = α ∧ η (Fin.last r) = β

/-- Definitional expansion of `strictChains`. -/
theorem strictChains_def (m : ℕ) (α β : Fin m) (r : ℕ) :
    strictChains m α β r =
      Finset.univ.filter fun η ↦
        (∀ t : Fin r, η t.castSucc < η t.succ) ∧ η 0 = α ∧ η (Fin.last r) = β := by rfl

/-- Membership characterization for `strictChains` in terms of `StrictMono`. -/
@[simp, grind =]
theorem mem_strictChains_iff {m r : ℕ} {α β : Fin m} {η : Fin (r + 1) → Fin m} :
    η ∈ strictChains m α β r ↔ StrictMono η ∧ η 0 = α ∧ η (Fin.last r) = β := by
  simp only [strictChains, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.strictMono_iff_lt_succ]

/-- For a strictly monotone function `η : Fin (r + 1) → Fin m`, `(η 0 : ℕ) + t ≤ (η t : ℕ)`. -/
theorem strictMono_fin_add_le {m r : ℕ} {η : Fin (r + 1) → Fin m} (hη : StrictMono η)
    (t : Fin (r + 1)) : (η 0 : ℕ) + (t : ℕ) ≤ (η t : ℕ) := by
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hlt : (η k.castSucc : ℕ) < (η k.succ : ℕ) := hη Fin.castSucc_lt_succ
    simp only [Fin.val_succ, Fin.val_castSucc] at ih hlt ⊢; omega

private lemma strictMono_fin_sub_le {m r : ℕ} {η : Fin (r + 1) → Fin m} (hη : StrictMono η)
    (t : Fin (r + 1)) : (η t : ℕ) + (r - (t : ℕ)) ≤ (η (Fin.last r) : ℕ) := by
  suffices h : ∀ k : ℕ, ∀ s : Fin (r + 1), (s : ℕ) + k = r →
      (η s : ℕ) + k ≤ (η (Fin.last r) : ℕ) from h (r - (t : ℕ)) t (by omega)
  intro k; induction k with
  | zero => intro s hs; have : s = Fin.last r := Fin.ext (by simpa using hs); simp [this]
  | succ k ih =>
    intro s hs; let s' : Fin (r + 1) := ⟨(s : ℕ) + 1, by omega⟩
    have hlt : (η s : ℕ) < (η s' : ℕ) := hη (Fin.mk_lt_mk.mpr (by omega))
    have hstep := ih s' (by dsimp [s']; omega); omega

/-- There are no strictly increasing chains of length `r` from `α` to `β` when `β < α + r`. -/
theorem strictChains_eq_empty_of_lt {m r : ℕ} {α β : Fin m} (h : (β : ℕ) < (α : ℕ) + r) :
    strictChains m α β r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun η hη ↦ by
    rw [mem_strictChains_iff] at hη
    have hle := strictMono_fin_add_le hη.1 (Fin.last r)
    rw [hη.2.1, hη.2.2, Fin.val_last] at hle; omega

/-- At weight `0` with equal endpoints, `strictChains m α α 0` is `{fun _ ↦ α}`. -/
@[simp]
theorem strictChains_zero_self {m : ℕ} (α : Fin m) : strictChains m α α 0 = {fun _ ↦ α} := by
  ext η; simp only [mem_strictChains_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h0, _⟩ ↦ funext fun t ↦ by rw [Fin.eq_zero t, h0], fun h ↦ ?_⟩
  subst h
  exact ⟨fun a b hab ↦ absurd (by rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact hab)
    (lt_irrefl _), rfl, rfl⟩

/-- At weight `0` with distinct endpoints, `strictChains m α β 0` is empty. -/
theorem strictChains_zero_of_ne {m : ℕ} {α β : Fin m} (hne : α ≠ β) :
    strictChains m α β 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun η hη ↦ by
    rw [mem_strictChains_iff] at hη; exact hne (hη.2.1.symm.trans hη.2.2)

/-- At weight `1` with `α < β`, `strictChains m α β 1` is `{![α, β]}`. -/
theorem strictChains_one_of_lt {m : ℕ} {α β : Fin m} (hαβ : α < β) :
    strictChains m α β 1 = {![α, β]} := by
  ext η; simp only [mem_strictChains_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h0, h1⟩ ↦ funext fun t ↦ by fin_cases t; exacts [h0, h1], fun h ↦ ?_⟩
  subst h; exact ⟨Fin.strictMono_iff_lt_succ.mpr fun t ↦ by fin_cases t; exact hαβ, rfl, rfl⟩

/-- At weight `1` with `¬ α < β`, `strictChains m α β 1` is empty. -/
theorem strictChains_one_of_not_lt {m : ℕ} {α β : Fin m} (h : ¬ α < β) :
    strictChains m α β 1 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun η hη ↦ by
    rw [mem_strictChains_iff] at hη
    have hlt : η 0 < η 1 := hη.1 (by decide)
    rw [hη.2.1, show (1 : Fin 2) = Fin.last 1 from rfl, hη.2.2] at hlt; exact h hlt

/-- When `β = α + r`, the unique chain in `strictChains m α β r` is `t ↦ α + t`. -/
theorem strictChains_eq_singleton_of_add {m r : ℕ} {α β : Fin m}
    (hαβ : (β : ℕ) = (α : ℕ) + r) :
    strictChains m α β r = {fun t : Fin (r + 1) ↦ ⟨(α : ℕ) + (t : ℕ), by omega⟩} := by
  ext η; simp only [mem_strictChains_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hmono, h0, hlast⟩; funext t
    have hlo : (α : ℕ) + (t : ℕ) ≤ (η t : ℕ) := by
      simpa [h0] using strictMono_fin_add_le hmono t
    have hhi : (η t : ℕ) + (r - (t : ℕ)) ≤ (β : ℕ) := by
      simpa [hlast] using strictMono_fin_sub_le hmono t
    exact Fin.ext (by dsimp; omega)
  · rintro rfl
    exact ⟨Fin.strictMono_iff_lt_succ.mpr fun t ↦ Fin.mk_lt_mk.mpr (by simp),
      Fin.ext (by simp), Fin.ext (by simp [hαβ])⟩

/-- Inductive decomposition of sums over `strictChains m α β (r + 1)` by splitting off `η 1 > α`. -/
theorem sum_strictChains_succ {M : Type*} [AddCommMonoid M] {m r : ℕ} (α β : Fin m)
    (F : (Fin (r + 2) → Fin m) → M) :
    ∑ η ∈ strictChains m α β (r + 1), F η =
      ∑ γ ∈ Finset.univ.filter (α < ·),
        ∑ η' ∈ strictChains m γ β r, F (Fin.cons α η') := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun η _ ↦ ⟨η 1, η ∘ Fin.succ⟩) ?_ ?_ ?_ ?_
  · intro η hη; rw [mem_strictChains_iff] at hη
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_strictChains_iff]
    refine ⟨?_, hη.1.comp Fin.strictMono_succ, rfl, ?_⟩
    · have h01 : η 0 < η 1 := hη.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one); rwa [hη.2.1] at h01
    · simpa [Function.comp_apply, Fin.succ_last] using hη.2.2
  · intro η₁ hη₁ η₂ hη₂ heq; rw [mem_strictChains_iff] at hη₁ hη₂
    have htail : η₁ ∘ Fin.succ = η₂ ∘ Fin.succ := by simpa using congrArg Sigma.snd heq
    funext t; induction t using Fin.cases with
    | zero => exact hη₁.2.1.trans hη₂.2.1.symm
    | succ k => exact congrFun htail k
  · rintro ⟨γ, η'⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_strictChains_iff] at hmem
    rcases hmem with ⟨hαγ, hmono', h0', hlast'⟩
    refine ⟨Fin.cons α η', ?_, Sigma.ext (by simpa using h0') (heq_of_eq (funext fun k ↦ by simp))⟩
    rw [mem_strictChains_iff]
    refine ⟨Fin.strictMono_iff_lt_succ.mpr fun t ↦ ?_, rfl, by simpa [← Fin.succ_last] using hlast'⟩
    induction t using Fin.cases with
    | zero => simpa [h0'] using hαγ
    | succ k => simpa using hmono' Fin.castSucc_lt_succ
  · intro η hη; rw [mem_strictChains_iff] at hη
    congr 1; funext t; induction t using Fin.cases with
    | zero => exact hη.2.1
    | succ k => rfl

end StrictChains

/-! ### 2. Word-level multi-index polynomials and the generalized product formula -/

section WordMip

variable {n m : ℕ}

/-- The diagonal-factor multivariate polynomial `wordMipPoly R w idx` in
`MvPolynomial (Fin (r + 1) × Fin n) R` associated with a word `w : List (Fin n)` and off-diagonal
jump variable indices `idx : Fin r → Fin n`, defined recursively on `(r, w)`. -/
noncomputable def wordMipPoly (R : Type*) [CommSemiring R] {n : ℕ} :
    ∀ {r : ℕ}, List (Fin n) → (Fin r → Fin n) → MvPolynomial (Fin (r + 1) × Fin n) R
  | 0, [], _ => 1
  | 0, x :: w, idx => MvPolynomial.X (0, x) * wordMipPoly R w idx
  | _ + 1, [], _ => 0
  | _ + 1, x :: w, idx =>
    MvPolynomial.X (0, x) * wordMipPoly R w idx +
      if x = idx 0 then
        MvPolynomial.rename (Prod.map Fin.succ id) (wordMipPoly R w (idx ∘ Fin.succ))
      else 0

/-- Weight-`0` base case of `wordMipPoly` on the empty word. -/
@[simp, grind =]
theorem wordMipPoly_zero_nil (R : Type*) [CommSemiring R] {n : ℕ} (idx : Fin 0 → Fin n) :
    wordMipPoly R ([] : List (Fin n)) idx = 1 := by rfl

/-- Weight-`0` cons step of `wordMipPoly`. -/
@[simp, grind =]
theorem wordMipPoly_zero_cons (R : Type*) [CommSemiring R] {n : ℕ} (x : Fin n) (w : List (Fin n))
    (idx : Fin 0 → Fin n) :
    wordMipPoly R (x :: w) idx = MvPolynomial.X (0, x) * wordMipPoly R w idx := by rfl

/-- Positive-weight base case of `wordMipPoly` on the empty word. -/
@[simp, grind =]
theorem wordMipPoly_succ_nil (R : Type*) [CommSemiring R] {n r : ℕ} (idx : Fin (r + 1) → Fin n) :
    wordMipPoly R ([] : List (Fin n)) idx = 0 := by rfl

/-- Positive-weight cons step of `wordMipPoly`. -/
@[simp, grind =]
theorem wordMipPoly_succ_cons (R : Type*) [CommSemiring R] {n r : ℕ} (x : Fin n) (w : List (Fin n))
    (idx : Fin (r + 1) → Fin n) :
    wordMipPoly R (x :: w) idx =
      MvPolynomial.X (0, x) * wordMipPoly R w idx +
        if x = idx 0 then
          MvPolynomial.rename (Prod.map Fin.succ id) (wordMipPoly R w (idx ∘ Fin.succ))
        else 0 := by rfl

/-- At weight `0`, `wordMipPoly R w idx` is the product of `0`-th diagonal variables along `w`. -/
theorem wordMipPoly_zero_eq_prod (R : Type*) [CommSemiring R] {n : ℕ}
    (w : List (Fin n)) (idx : Fin 0 → Fin n) :
    wordMipPoly R w idx = ∏ j : Fin w.length, MvPolynomial.X (0, w[j]) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [wordMipPoly_zero_cons, ih]
    change MvPolynomial.X (0, x) * ∏ j : Fin w.length, MvPolynomial.X (0, w[j]) =
      ∏ j : Fin (w.length + 1), MvPolynomial.X (0, (x :: w)[j])
    rw [Fin.prod_univ_succ]; rfl

/-- `wordMipPoly R w idx` vanishes whenever the word length is strictly less than the weight `r`. -/
theorem wordMipPoly_eq_zero_of_length_lt (R : Type*) [CommSemiring R] {n r : ℕ}
    {w : List (Fin n)} (h : w.length < r) (idx : Fin r → Fin n) :
    wordMipPoly R w idx = 0 := by
  induction w generalizing r with
  | nil => cases r with | zero => omega | succ r => simp
  | cons x w ih =>
    cases r with
    | zero => omega
    | succ r =>
      have h1 : w.length < r + 1 := by simp only [List.length_cons] at h; omega
      have h2 : w.length < r := by simp only [List.length_cons] at h; omega
      rw [wordMipPoly_succ_cons, ih h1, ih h2, mul_zero, map_zero, ite_self, add_zero]

/-- Given jump positions `s : Fin r → Fin k` and a word position `j : Fin k`, `jumpLevel s j` is
the number of jumps strictly preceding `j`. -/
def jumpLevel {r k : ℕ} (s : Fin r → Fin k) (j : Fin k) : Fin (r + 1) :=
  ⟨(Finset.univ.filter fun t : Fin r ↦ s t < j).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Definitional expansion of `jumpLevel`. -/
theorem jumpLevel_def {r k : ℕ} (s : Fin r → Fin k) (j : Fin k) :
    jumpLevel s j =
      ⟨(Finset.univ.filter fun t : Fin r ↦ s t < j).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ := by rfl

/-- The finite set of strictly increasing jump-position tuples `s : Fin r → Fin k`. -/
def strictJumps (k r : ℕ) : Finset (Fin r → Fin k) :=
  Finset.univ.filter fun s ↦ ∀ a b : Fin r, a < b → s a < s b

/-- Definitional expansion of `strictJumps`. -/
theorem strictJumps_def (k r : ℕ) :
    strictJumps k r = Finset.univ.filter fun s ↦ ∀ a b : Fin r, a < b → s a < s b := by rfl

/-- Membership characterization for `strictJumps`. -/
@[simp, grind =]
theorem mem_strictJumps_iff {k r : ℕ} {s : Fin r → Fin k} :
    s ∈ strictJumps k r ↔ StrictMono s := by simp [strictJumps, StrictMono]

/-- The finite set of strictly increasing jump-position tuples `s : Fin r → Fin w.length` whose
word letters match `idx : Fin r → Fin n`. -/
def wordJumpPositions {n r : ℕ} (w : List (Fin n)) (idx : Fin r → Fin n) :
    Finset (Fin r → Fin w.length) :=
  (strictJumps w.length r).filter fun s ↦ ∀ t : Fin r, w[s t] = idx t

/-- Definitional expansion of `wordJumpPositions`. -/
theorem wordJumpPositions_def {n r : ℕ} (w : List (Fin n)) (idx : Fin r → Fin n) :
    wordJumpPositions w idx =
      (strictJumps w.length r).filter fun s ↦ ∀ t : Fin r, w[s t] = idx t := by rfl

/-- Membership characterization for `wordJumpPositions`. -/
@[simp, grind =]
theorem mem_wordJumpPositions_iff {n r : ℕ} {w : List (Fin n)} {idx : Fin r → Fin n}
    {s : Fin r → Fin w.length} :
    s ∈ wordJumpPositions w idx ↔ StrictMono s ∧ ∀ t : Fin r, w[s t] = idx t := by
  simp [wordJumpPositions]

private lemma getElem_cons_pred {α : Type*} (x : α) (w : List α) {i : Fin (w.length + 1)}
    (hi : i ≠ 0) : w[i.pred hi] = (x :: w)[i] := by
  cases i using Fin.cases with | zero => exact absurd rfl hi | succ k => rfl

private lemma jumpLevel_succ_comp_zero {r k : ℕ} (s' : Fin r → Fin k) :
    jumpLevel (Fin.succ ∘ s') (0 : Fin (k + 1)) = 0 :=
  Fin.ext (by change (Finset.univ.filter fun t : Fin r ↦ (s' t).succ < 0).card = 0; simp)

private lemma jumpLevel_succ_comp_succ {r k : ℕ} (s' : Fin r → Fin k) (j : Fin k) :
    jumpLevel (Fin.succ ∘ s') j.succ = jumpLevel s' j :=
  Fin.ext (by
    change (Finset.univ.filter fun t : Fin r ↦ (s' t).succ < j.succ).card =
      (Finset.univ.filter fun t : Fin r ↦ s' t < j).card; simp)

private lemma jumpLevel_cons_zero_succ {r k : ℕ} (s' : Fin r → Fin k) (j : Fin k) :
    jumpLevel (Fin.cons (α := fun _ ↦ Fin (k + 1)) 0 (Fin.succ ∘ s')) j.succ =
      (jumpLevel s' j).succ := by
  apply Fin.ext
  simp only [jumpLevel, Fin.val_succ, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Function.comp_apply, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]; omega

private lemma prod_nonJump_succ_comp {R : Type*} [CommSemiring R] {r : ℕ} (x : Fin n)
    (w' : List (Fin n)) (s' : Fin r → Fin w'.length) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (x :: w').length ↦ ∀ t : Fin r, (s' t).succ ≠ j),
        (MvPolynomial.X (jumpLevel (Fin.succ ∘ s') j, (x :: w')[j]) :
          MvPolynomial (Fin (r + 1) × Fin n) R) =
      MvPolynomial.X (0, x) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin w'.length ↦ ∀ t : Fin r, s' t ≠ j),
          MvPolynomial.X (jumpLevel s' j, w'[j]) := by
  change ∏ j ∈ Finset.univ.filter (fun j : Fin (w'.length + 1) ↦ ∀ t : Fin r, (s' t).succ ≠ j),
      (MvPolynomial.X (jumpLevel (Fin.succ ∘ s') j, (x :: w')[j]) :
        MvPolynomial (Fin (r + 1) × Fin n) R) = _
  rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]
  simp [jumpLevel_succ_comp_zero, jumpLevel_succ_comp_succ]

private lemma prod_nonJump_cons_zero {R : Type*} [CommSemiring R] {r : ℕ} (x : Fin n)
    (w' : List (Fin n)) (s' : Fin r → Fin w'.length) :
    let s : Fin (r + 1) → Fin (w'.length + 1) :=
      Fin.cons (α := fun _ ↦ Fin (w'.length + 1)) 0 (Fin.succ ∘ s')
    ∏ j ∈ Finset.univ.filter (fun j : Fin (w'.length + 1) ↦ ∀ t : Fin (r + 1), s t ≠ j),
        (MvPolynomial.X (jumpLevel s j, (x :: w')[j]) : MvPolynomial (Fin (r + 2) × Fin n) R) =
      MvPolynomial.rename (Prod.map Fin.succ id)
        (∏ j ∈ Finset.univ.filter (fun j : Fin w'.length ↦ ∀ t : Fin r, s' t ≠ j),
          MvPolynomial.X (jumpLevel s' j, w'[j])) := by
  intro s
  rw [Finset.prod_filter, Fin.prod_univ_succ, map_prod, Finset.prod_filter]
  have h0 : ¬ ∀ t : Fin (r + 1), s t ≠ 0 := fun h ↦ h 0 rfl
  have hiff : ∀ j : Fin w'.length, (∀ t : Fin (r + 1), s t ≠ j.succ) ↔ ∀ t : Fin r, s' t ≠ j :=
    fun j ↦ by simp [s, Fin.forall_fin_succ, (Fin.succ_ne_zero j).symm]
  simp only [h0, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : ∀ t : Fin r, s' t ≠ j
  · simp [(hiff j).mpr hj, hj, s, jumpLevel_cons_zero_succ, MvPolynomial.rename_X]
  · simp [mt (hiff j).mp hj, hj]

/-- Explicit jump-position sum characterization of `wordMipPoly R w idx`, matching equation
`\label{eq:step-r}` in `sec_poly_and_power.tex`. -/
theorem wordMipPoly_eq_sum (R : Type*) [CommSemiring R] {n r : ℕ}
    (w : List (Fin n)) (idx : Fin r → Fin n) :
    wordMipPoly R w idx =
      ∑ s ∈ wordJumpPositions w idx,
        ∏ j ∈ Finset.univ.filter (fun j : Fin w.length ↦ ∀ t : Fin r, s t ≠ j),
          MvPolynomial.X (jumpLevel s j, w[j]) := by
  induction w generalizing r with
  | nil =>
    cases r with
    | zero =>
      have hw : wordJumpPositions ([] : List (Fin n)) idx = {Fin.elim0} := by
        ext s; simp only [mem_wordJumpPositions_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦
          h ▸ ⟨fun a ↦ Fin.elim0 a, fun t ↦ Fin.elim0 t⟩⟩
      simp [hw]
    | succ r =>
      have hw : wordJumpPositions ([] : List (Fin n)) idx = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun s _ ↦ Fin.elim0 (s 0)
      simp [hw]
  | cons x w' ih =>
    cases r with
    | zero =>
      have hw : wordJumpPositions (x :: w') idx = {Fin.elim0} := by
        ext s; simp only [mem_wordJumpPositions_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦
          h ▸ ⟨fun a ↦ Fin.elim0 a, fun t ↦ Fin.elim0 t⟩⟩
      rw [wordMipPoly_zero_eq_prod, hw, Finset.sum_singleton]
      have hfilt : (Finset.univ.filter fun j : Fin (x :: w').length ↦
          ∀ t : Fin 0, Fin.elim0 t ≠ j) = Finset.univ := by ext j; simp
      rw [hfilt]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show jumpLevel (Fin.elim0 : Fin 0 → Fin (x :: w').length) j = 0 from
        Fin.ext (by simp [jumpLevel])]
    | succ r =>
      rw [wordMipPoly_succ_cons, ih idx, ih (idx ∘ Fin.succ)]; symm
      rw [← Finset.sum_filter_add_sum_filter_not (wordJumpPositions (x :: w') idx)
        (fun s ↦ s 0 ≠ 0)]
      congr 1
      · rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun s' _ ↦ Fin.succ ∘ s') ?_ ?_ ?_ (fun s' _ ↦
          (prod_nonJump_succ_comp x w' s').symm)
        · intro s' hs'; rw [mem_wordJumpPositions_iff] at hs'
          rw [Finset.mem_filter, mem_wordJumpPositions_iff]
          exact ⟨⟨Fin.strictMono_succ.comp hs'.1, fun t ↦ by simpa using hs'.2 t⟩,
            Fin.succ_ne_zero _⟩
        · intro s₁ _ s₂ _ h; funext t; exact Fin.succ_injective _ (congrFun h t)
        · intro s hs; rw [Finset.mem_filter, mem_wordJumpPositions_iff] at hs
          have hpos : ∀ t : Fin (r + 1), s t ≠ 0 := fun t ht ↦
            hs.2 (le_antisymm (ht ▸ hs.1.1.monotone (Fin.zero_le t)) (Fin.zero_le _))
          refine ⟨fun t ↦ (s t).pred (hpos t), ?_, funext fun t ↦ Fin.succ_pred (s t) (hpos t)⟩
          rw [mem_wordJumpPositions_iff]
          refine ⟨fun a b hab ↦ ?_, fun t ↦ by rw [getElem_cons_pred]; exact hs.1.2 t⟩
          have hlt := hs.1.1 hab
          rw [← Fin.succ_pred (s a) (hpos a), ← Fin.succ_pred (s b) (hpos b),
            Fin.succ_lt_succ_iff] at hlt; exact hlt
      · by_cases hx : x = idx 0
        · subst hx; simp only [↓reduceIte, map_sum]; symm
          refine Finset.sum_bij
            (fun s' _ ↦ Fin.cons (α := fun _ ↦ Fin (w'.length + 1)) 0 (Fin.succ ∘ s')) ?_ ?_ ?_
            (fun s' _ ↦ (prod_nonJump_cons_zero (idx 0) w' s').symm)
          · intro s' hs'; rw [mem_wordJumpPositions_iff] at hs'
            rw [Finset.mem_filter, mem_wordJumpPositions_iff]
            refine ⟨⟨fun a b hab ↦ ?_, fun t ↦ ?_⟩, by simp⟩
            · cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact absurd hab (lt_irrefl _)
                | succ b => simp [Fin.succ_pos]
              | succ a =>
                cases b using Fin.cases with
                | zero => exact absurd hab (Fin.not_lt_zero _)
                | succ b => simpa using hs'.1 (Fin.succ_lt_succ_iff.mp hab)
            · induction t using Fin.cases with | zero => rfl | succ u => simpa using hs'.2 u
          · intro s₁ _ s₂ _ h; funext t
            exact Fin.succ_injective _ (by simpa using congrFun h t.succ)
          · intro s hs; rw [Finset.mem_filter, mem_wordJumpPositions_iff, not_not] at hs
            have hpos : ∀ t : Fin r, s t.succ ≠ 0 := fun t ht ↦ by
              have hlt : s 0 < s t.succ := hs.1.1 (Fin.succ_pos t)
              rw [hs.2, ht] at hlt; exact lt_irrefl _ hlt
            refine ⟨fun t ↦ (s t.succ).pred (hpos t), ?_, funext fun t ↦ ?_⟩
            · rw [mem_wordJumpPositions_iff]
              refine ⟨fun a b hab ↦ ?_, fun t ↦ by rw [getElem_cons_pred]; exact hs.1.2 t.succ⟩
              have hlt := hs.1.1 (Fin.succ_lt_succ_iff.mpr hab)
              rw [← Fin.succ_pred (s a.succ) (hpos a), ← Fin.succ_pred (s b.succ) (hpos b),
                Fin.succ_lt_succ_iff] at hlt; exact hlt
            · induction t using Fin.cases with
              | zero => exact hs.2.symm | succ u => exact Fin.succ_pred (s u.succ) (hpos u)
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_filter, mem_wordJumpPositions_iff, not_not] at hs
          exact absurd (show (x :: w')[(0 : Fin (w'.length + 1))] = idx 0 by
            simpa [hs.2] using hs.1.2 0) hx

section

variable {R : Type*} [CommSemiring R]

/-- The weight-`r` component $P_{\alpha\beta}^{(r)}(\Lambda_k(I))$ of the `(α, β)` entry of
`(w.map u).prod`. -/
noncomputable def wordWeightEntry (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α β : Fin m) (r : ℕ) : R :=
  ∑ η ∈ strictChains m α β r,
    ∑ idx : Fin r → Fin n,
      MvPolynomial.eval
        (fun q : Fin (r + 1) × Fin n ↦ (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
        (wordMipPoly R w idx) *
      ∏ t : Fin r, (u (idx t) : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ)

/-- Definitional expansion of `wordWeightEntry`. -/
theorem wordWeightEntry_def (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α β : Fin m) (r : ℕ) :
    wordWeightEntry u w α β r =
      ∑ η ∈ strictChains m α β r,
        ∑ idx : Fin r → Fin n,
          MvPolynomial.eval
            (fun q : Fin (r + 1) × Fin n ↦ (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
            (wordMipPoly R w idx) *
          ∏ t : Fin r, (u (idx t) : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ) := by rfl

/-- `wordWeightEntry u w α β r` vanishes whenever `(β : ℕ) < (α : ℕ) + r`. -/
theorem wordWeightEntry_eq_zero_of_lt (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    {α β : Fin m} {r : ℕ} (h : (β : ℕ) < (α : ℕ) + r) : wordWeightEntry u w α β r = 0 := by
  rw [wordWeightEntry_def, strictChains_eq_empty_of_lt h, Finset.sum_empty]

/-- At weight `0` on the diagonal `(α, α)`, `wordWeightEntry` is the product of `(α, α)` entries. -/
@[simp]
theorem wordWeightEntry_zero_self (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α : Fin m) :
    wordWeightEntry u w α α 0 = ∏ j : Fin w.length, (u w[j] : Matrix (Fin m) (Fin m) R) α α := by
  rw [wordWeightEntry_def, strictChains_zero_self, Finset.sum_singleton, Fintype.sum_unique]
  simp [wordMipPoly_zero_eq_prod]

/-- At weight `0` off the diagonal (`α ≠ β`), `wordWeightEntry` vanishes. -/
theorem wordWeightEntry_zero_of_ne (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    {α β : Fin m} (hne : α ≠ β) : wordWeightEntry u w α β 0 = 0 := by
  rw [wordWeightEntry_def, strictChains_zero_of_ne hne, Finset.sum_empty]

/-- Explicit double-sum expansion of `wordWeightEntry` over strictly increasing chains `η` and
jump positions `s`, matching equation `\label{eq:step-r}`. -/
theorem wordWeightEntry_eq_sum_jumpPositions (u : Fin n → UpperTriangularAlg R m)
    (w : List (Fin n)) (α β : Fin m) (r : ℕ) :
    wordWeightEntry u w α β r =
      ∑ η ∈ strictChains m α β r,
        ∑ s ∈ strictJumps w.length r,
          (∏ j ∈ Finset.univ.filter (fun j : Fin w.length ↦ ∀ t : Fin r, s t ≠ j),
            (u w[j] : Matrix (Fin m) (Fin m) R) (η (jumpLevel s j)) (η (jumpLevel s j))) *
          ∏ t : Fin r, (u w[s t] : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ) := by
  rw [wordWeightEntry_def]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hterm : ∀ idx : Fin r → Fin n,
      MvPolynomial.eval
        (fun q : Fin (r + 1) × Fin n ↦ (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
        (wordMipPoly R w idx) *
      ∏ t : Fin r, (u (idx t) : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ) =
      ∑ s ∈ strictJumps w.length r,
        if idx = fun t ↦ w[s t] then
          (∏ j ∈ Finset.univ.filter (fun j : Fin w.length ↦ ∀ t : Fin r, s t ≠ j),
            (u w[j] : Matrix (Fin m) (Fin m) R) (η (jumpLevel s j)) (η (jumpLevel s j))) *
          ∏ t : Fin r, (u w[s t] : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ)
        else 0 := by
    intro idx
    rw [wordMipPoly_eq_sum, map_sum, Finset.sum_mul, wordJumpPositions_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have heq : (∀ t : Fin r, w[s t] = idx t) ↔ idx = fun t ↦ w[s t] :=
      ⟨fun h ↦ funext fun t ↦ (h t).symm, fun h t ↦ (congrFun h t).symm⟩
    by_cases h : idx = fun t ↦ w[s t]
    · subst h; simp only [implies_true, ↓reduceIte, map_prod, MvPolynomial.eval_X]
    · have h1 : ¬ ∀ t : Fin r, w[s t] = idx t := mt heq.mp h
      simp only [h1, h, ↓reduceIte]
  calc
    ∑ idx : Fin r → Fin n, _ =
        ∑ idx : Fin r → Fin n, ∑ s ∈ strictJumps w.length r,
          if idx = fun t ↦ w[s t] then _ else 0 := Finset.sum_congr rfl fun idx _ ↦ hterm idx
    _ = ∑ s ∈ strictJumps w.length r, ∑ idx : Fin r → Fin n,
          if idx = fun t ↦ w[s t] then _ else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ ↦ by simp

/-- Recursive cons step for `wordWeightEntry` at positive weight. -/
theorem wordWeightEntry_cons_succ (u : Fin n → UpperTriangularAlg R m) (x : Fin n)
    (w : List (Fin n)) (α β : Fin m) (r : ℕ) :
    wordWeightEntry u (x :: w) α β (r + 1) =
      (u x : Matrix (Fin m) (Fin m) R) α α * wordWeightEntry u w α β (r + 1) +
        ∑ γ ∈ Finset.univ.filter (α < ·),
          (u x : Matrix (Fin m) (Fin m) R) α γ * wordWeightEntry u w γ β r := by
  let M : Fin n → Matrix (Fin m) (Fin m) R := fun i ↦ (u i : Matrix (Fin m) (Fin m) R)
  rw [wordWeightEntry_def]
  have hsplit : ∀ η ∈ strictChains m α β (r + 1),
      ∑ idx : Fin (r + 1) → Fin n,
        MvPolynomial.eval (fun q : Fin (r + 2) × Fin n ↦ M q.2 (η q.1) (η q.1))
          (wordMipPoly R (x :: w) idx) *
        ∏ t : Fin (r + 1), M (idx t) (η t.castSucc) (η t.succ) =
      M x α α * (∑ idx : Fin (r + 1) → Fin n,
          MvPolynomial.eval (fun q : Fin (r + 2) × Fin n ↦ M q.2 (η q.1) (η q.1))
            (wordMipPoly R w idx) *
          ∏ t : Fin (r + 1), M (idx t) (η t.castSucc) (η t.succ)) +
      M x α (η 1) * (∑ idx' : Fin r → Fin n,
          MvPolynomial.eval (fun q : Fin (r + 1) × Fin n ↦ M q.2 (η q.1.succ) (η q.1.succ))
            (wordMipPoly R w idx') *
          ∏ t : Fin r, M (idx' t) (η t.castSucc.succ) (η t.succ.succ)) := by
    intro η hη
    have hη0 : η 0 = α := (mem_strictChains_iff.mp hη).2.1
    simp only [wordMipPoly_succ_cons, map_add, map_mul, MvPolynomial.eval_X, hη0, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    let e : (Fin n × (Fin r → Fin n)) ≃ (Fin (r + 1) → Fin n) :=
      Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin n)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ i₀ : Fin n,
        ∑ idx' : Fin r → Fin n,
          MvPolynomial.eval (fun q : Fin (r + 2) × Fin n ↦ M q.2 (η q.1) (η q.1))
            (if x = e (i₀, idx') 0 then
              MvPolynomial.rename (Prod.map Fin.succ id)
                (wordMipPoly R w (e (i₀, idx') ∘ Fin.succ))
            else 0) *
          ∏ t : Fin (r + 1), M (e (i₀, idx') t) (η t.castSucc) (η t.succ) =
        if i₀ = x then
          M x α (η 1) * ∑ idx' : Fin r → Fin n,
            MvPolynomial.eval (fun q : Fin (r + 1) × Fin n ↦ M q.2 (η q.1.succ) (η q.1.succ))
              (wordMipPoly R w idx') *
            ∏ t : Fin r, M (idx' t) (η t.castSucc.succ) (η t.succ.succ)
        else 0 := by
      intro i₀
      have he0 : ∀ idx' : Fin r → Fin n, e (i₀, idx') 0 = i₀ := fun _ ↦ rfl
      have hes : ∀ idx' : Fin r → Fin n, e (i₀, idx') ∘ Fin.succ = idx' := fun idx' ↦
        funext fun t ↦ by simp [e]
      by_cases hi₀ : i₀ = x
      · subst hi₀
        simp only [he0, hes, ↓reduceIte, Fin.prod_univ_succ, Fin.castSucc_zero,
          Fin.succ_zero_eq_one, hη0, MvPolynomial.eval_rename, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        have hcomp : ((fun q : Fin (r + 2) × Fin n ↦ M q.2 (η q.1) (η q.1)) ∘
            Prod.map Fin.succ id) =
            (fun q : Fin (r + 1) × Fin n ↦ M q.2 (η q.1.succ) (η q.1.succ)) := rfl
        have hprod : ∏ t : Fin r, M (e (i₀, idx') t.succ) (η t.succ.castSucc) (η t.succ.succ) =
            ∏ t : Fin r, M (idx' t) (η t.castSucc.succ) (η t.succ.succ) :=
          Finset.prod_congr rfl fun t _ ↦ by
            simp only [e, Fin.consEquiv_apply, Fin.cons_succ, Fin.castSucc_succ]
        rw [hcomp, hprod]; ring
      · simp [he0, hi₀, Ne.symm hi₀]
    simp_rw [hinner]
    simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; rw [sum_strictChains_succ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [wordWeightEntry_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η' hη' ↦ ?_
  simp only [M, Fin.cons_one, (mem_strictChains_iff.mp hη').2.1, Fin.cons_succ]

/-- Full-range weight expansion for any `(α, β)` entry of an upper-triangular matrix product. -/
theorem list_prod_map_apply_eq_sum_range (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α β : Fin m) :
    ((w.map u).prod : Matrix (Fin m) (Fin m) R) α β =
      ∑ r ∈ Finset.range m, wordWeightEntry u w α β r := by
  induction w generalizing α with
  | nil =>
    have h1 : ((([] : List (Fin n)).map u).prod : Matrix (Fin m) (Fin m) R) α β =
        if α = β then 1 else 0 := by simp [Matrix.one_apply]
    rw [h1, Finset.sum_eq_single 0]
    · by_cases hαβ : α = β
      · subst hαβ; simp
      · simp [hαβ, wordWeightEntry_zero_of_ne u ([] : List (Fin n)) hαβ]
    · intro r _ hr0
      cases r with | zero => exact absurd rfl hr0 | succ r => simp [wordWeightEntry_def]
    · intro h0; exact absurd (Finset.mem_range.mpr α.pos) h0
  | cons x w ih =>
    have hprod : (((x :: w).map u).prod : Matrix (Fin m) (Fin m) R) α β =
        ∑ γ : Fin m, (u x : Matrix (Fin m) (Fin m) R) α γ *
          ((w.map u).prod : Matrix (Fin m) (Fin m) R) γ β := by simp [Matrix.mul_apply]
    rw [hprod]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt α.pos)
    rw [Finset.sum_range_succ']
    have hr0 : wordWeightEntry u (x :: w) α β 0 =
        (u x : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) α α * wordWeightEntry u w α β 0 := by
      by_cases hαβ : α = β
      · subst hαβ; simp only [wordWeightEntry_zero_self]
        change ∏ j : Fin (w.length + 1), (u (x :: w)[j] : Matrix _ _ R) α α = _
        rw [Fin.prod_univ_succ]; rfl
      · rw [wordWeightEntry_zero_of_ne u (x :: w) hαβ, wordWeightEntry_zero_of_ne u w hαβ, mul_zero]
    simp_rw [wordWeightEntry_cons_succ, Finset.sum_add_distrib]
    rw [hr0, ← Finset.mul_sum]
    have hrearr : ∀ (a b c d : R), a * b + c + a * d = a * (b + d) + c := fun _ _ _ _ ↦ by ring
    rw [hrearr, ← Finset.sum_range_succ' (fun r ↦ wordWeightEntry u w α β r) m', ← ih α,
      Finset.sum_comm]
    have hupper : ∑ γ ∈ Finset.univ.filter (α < ·),
        ∑ r ∈ Finset.range m',
          (u x : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) α γ * wordWeightEntry u w γ β r =
        ∑ γ ∈ Finset.univ.filter (α < ·),
          (u x : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) α γ *
            ((w.map u).prod : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) γ β := by
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [← Finset.mul_sum, ih γ, Finset.sum_range_succ,
        wordWeightEntry_eq_zero_of_lt u w
          (by have := (Finset.mem_filter.mp hγ).2; have := β.isLt; omega), add_zero]
    rw [hupper]
    have hzero_lt : ∑ γ ∈ Finset.univ.filter (· < α),
        (u x : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) α γ *
          ((w.map u).prod : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R) γ β = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ by
        rw [(Matrix.mem_blockTriangularSubalgebra.mp (u x).2) (Finset.mem_filter.mp hγ).2, zero_mul]
    have hpart : (Finset.univ : Finset (Fin (m' + 1))) =
        insert α ((Finset.univ.filter (α < ·)) ∪ (Finset.univ.filter (· < α))) := by
      ext γ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy γ α with hlt | rfl | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hgt)
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hzero_lt, add_zero]

/-- The `(α, α)` diagonal entry of `(w.map u).prod` is the product of `(α, α)` entries along `w`. -/
theorem list_prod_map_apply_diag (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α : Fin m) :
    ((w.map u).prod : Matrix (Fin m) (Fin m) R) α α =
      ∏ j : Fin w.length, (u w[j] : Matrix (Fin m) (Fin m) R) α α := by
  rw [list_prod_map_apply_eq_sum_range, Finset.sum_eq_single 0]
  · exact wordWeightEntry_zero_self u w α
  · intro r _ hr0; exact wordWeightEntry_eq_zero_of_lt u w (by omega)
  · intro h0; exact absurd (Finset.mem_range.mpr α.pos) h0

/-- **Generalized upper-triangular multiplication**:
for `α < β`, the `(α, β)` entry of `(w.map u).prod` sums `wordWeightEntry u w α β r` over
`r ∈ Finset.Icc 1 ((β : ℕ) - (α : ℕ))`. -/
theorem list_prod_map_apply_of_lt (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    {α β : Fin m} (hαβ : α < β) :
    ((w.map u).prod : Matrix (Fin m) (Fin m) R) α β =
      ∑ r ∈ Finset.Icc 1 ((β : ℕ) - (α : ℕ)), wordWeightEntry u w α β r := by
  rw [list_prod_map_apply_eq_sum_range]; symm
  refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
    (by have := (Finset.mem_Icc.mp hr).2; have := β.isLt; omega)) fun r _ hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact wordWeightEntry_zero_of_ne u w (ne_of_lt hαβ)
  · exact wordWeightEntry_eq_zero_of_lt u w (by omega)

end

end WordMip

/-! ### 3. Multi-index `p`-inductive polynomials, linearity, and polynomial entry expansion -/

section MipPoly

variable {R : Type*} [CommSemiring R] {n m : ℕ}

/-- The multi-index `p`-inductive polynomial `p_{i_1, ..., i_r}` in
`MvPolynomial (Fin (r + 1) × Fin n) R`, extending `wordMipPoly` `R`-linearly over `p`. -/
noncomputable def mipPoly (p : FreeAlgebra R (Fin n)) {r : ℕ} (idx : Fin r → Fin n) :
    MvPolynomial (Fin (r + 1) × Fin n) R :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.sum fun w c ↦
    c • wordMipPoly R w.toList idx

/-- Definitional expansion of `mipPoly`. -/
theorem mipPoly_def (p : FreeAlgebra R (Fin n)) {r : ℕ} (idx : Fin r → Fin n) :
    mipPoly p idx =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.sum fun w c ↦
        c • wordMipPoly R w.toList idx := by rfl

/-- `mipPoly` vanishes on the zero polynomial. -/
@[simp, grind =]
theorem mipPoly_zero {r : ℕ} (idx : Fin r → Fin n) :
    mipPoly (0 : FreeAlgebra R (Fin n)) idx = 0 := by simp [mipPoly]

/-- `mipPoly` is additive in `p`. -/
@[simp, grind =]
theorem mipPoly_add {r : ℕ} (p q : FreeAlgebra R (Fin n)) (idx : Fin r → Fin n) :
    mipPoly (p + q) idx = mipPoly p idx + mipPoly q idx := by
  simp only [mipPoly, map_add, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- `mipPoly` is homogeneous under `R`-scalar multiplication. -/
@[simp, grind =]
theorem mipPoly_smul {r : ℕ} (a : R) (p : FreeAlgebra R (Fin n)) (idx : Fin r → Fin n) :
    mipPoly (a • p) idx = a • mipPoly p idx := by
  simp only [mipPoly, map_smul, MonoidAlgebra.coeff_smul, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset Finsupp.support_smul (fun w _ hw ↦ by
    rw [Finsupp.notMem_support_iff] at hw; simp [hw])]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Finsupp.coe_smul, Pi.smul_apply, smul_assoc]

/-- `mipPoly` commutes with finite sums in `FreeAlgebra R (Fin n)`. -/
@[simp, grind =]
theorem mipPoly_sum {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → FreeAlgebra R (Fin n))
    (idx : Fin r → Fin n) :
    mipPoly (∑ i ∈ s, f i) idx = ∑ i ∈ s, mipPoly (f i) idx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, mipPoly_add, ih, Finset.sum_insert ha]

/-- On a generator word monomial `(w.map (FreeAlgebra.ι R)).prod`, `mipPoly` equals
`wordMipPoly`. -/
@[simp, grind =]
theorem mipPoly_list_prod_map_ι {r : ℕ} (w : List (Fin n)) (idx : Fin r → Fin n) :
    mipPoly ((w.map (FreeAlgebra.ι R)).prod) idx = wordMipPoly R w idx := by
  rw [mipPoly, equivMonoidAlgebraFreeMonoid_list_prod_map_ι, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun (u : FreeMonoid (Fin n)) c ↦ c • wordMipPoly R u.toList idx)
      (zero_smul _ _), one_smul, FreeMonoid.toList_ofList]

/-- At positive weight, `mipPoly` vanishes on scalar polynomials. -/
@[simp, grind =]
theorem mipPoly_algebraMap_succ {r : ℕ} (c : R) (idx : Fin (r + 1) → Fin n) :
    mipPoly (algebraMap R (FreeAlgebra R (Fin n)) c) idx = 0 := by
  have h : algebraMap R (FreeAlgebra R (Fin n)) c = c • (([] : List (Fin n)).map (ι R)).prod := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h, mipPoly_smul, mipPoly_list_prod_map_ι, wordMipPoly_succ_nil, smul_zero]

/-- At weight `1`, `mipPoly (FreeAlgebra.ι R i) idx` is `1` if `i = idx 0` and `0` otherwise. -/
@[simp, grind =]
theorem mipPoly_ι_one (i : Fin n) (idx : Fin 1 → Fin n) :
    mipPoly (FreeAlgebra.ι R i) idx = if i = idx 0 then 1 else 0 := by
  have h : FreeAlgebra.ι R i = (([i] : List (Fin n)).map (FreeAlgebra.ι R)).prod := by simp
  rw [h, mipPoly_list_prod_map_ι]; simp [wordMipPoly_succ_cons]

/-- At weight `r + 2`, `mipPoly` vanishes on single generators `FreeAlgebra.ι R i`. -/
@[simp, grind =]
theorem mipPoly_ι_succ_succ {r : ℕ} (i : Fin n) (idx : Fin (r + 2) → Fin n) :
    mipPoly (FreeAlgebra.ι R i) idx = 0 := by
  have h : FreeAlgebra.ι R i = (([i] : List (Fin n)).map (FreeAlgebra.ι R)).prod := by simp
  rw [h, mipPoly_list_prod_map_ι]; exact wordMipPoly_eq_zero_of_length_lt R (by simp) idx

/-- The weight-`r` component $P_{\alpha\beta}^{(r)}(p)$ of the `(α, β)` entry of `lift R u p`. -/
noncomputable def polyWeightEntry (u : Fin n → UpperTriangularAlg R m)
    (p : FreeAlgebra R (Fin n)) (α β : Fin m) (r : ℕ) : R :=
  ∑ η ∈ strictChains m α β r,
    ∑ idx : Fin r → Fin n,
      MvPolynomial.eval
        (fun q : Fin (r + 1) × Fin n ↦ (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
        (mipPoly p idx) *
      ∏ t : Fin r, (u (idx t) : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ)

/-- Definitional expansion of `polyWeightEntry`. -/
theorem polyWeightEntry_def (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    (α β : Fin m) (r : ℕ) :
    polyWeightEntry u p α β r =
      ∑ η ∈ strictChains m α β r,
        ∑ idx : Fin r → Fin n,
          MvPolynomial.eval
            (fun q : Fin (r + 1) × Fin n ↦ (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
            (mipPoly p idx) *
          ∏ t : Fin r, (u (idx t) : Matrix (Fin m) (Fin m) R) (η t.castSucc) (η t.succ) := by rfl

/-- `polyWeightEntry` vanishes on the zero polynomial. -/
@[simp, grind =]
theorem polyWeightEntry_zero (u : Fin n → UpperTriangularAlg R m) (α β : Fin m) (r : ℕ) :
    polyWeightEntry u (0 : FreeAlgebra R (Fin n)) α β r = 0 := by simp [polyWeightEntry]

/-- Additivity of `polyWeightEntry` (`sec_poly_and_power.tex`, linearity lemma (i)). -/
@[simp, grind =]
theorem polyWeightEntry_add (u : Fin n → UpperTriangularAlg R m) (p q : FreeAlgebra R (Fin n))
    (α β : Fin m) (r : ℕ) :
    polyWeightEntry u (p + q) α β r = polyWeightEntry u p α β r + polyWeightEntry u q α β r := by
  simp only [polyWeightEntry, mipPoly_add, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `polyWeightEntry` (`sec_poly_and_power.tex`, linearity lemma (ii)). -/
@[simp, grind =]
theorem polyWeightEntry_smul (u : Fin n → UpperTriangularAlg R m) (c : R)
    (p : FreeAlgebra R (Fin n)) (α β : Fin m) (r : ℕ) :
    polyWeightEntry u (c • p) α β r = c * polyWeightEntry u p α β r := by
  simp only [polyWeightEntry, mipPoly_smul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, mul_assoc, ← Finset.mul_sum]

/-- `polyWeightEntry` commutes with finite sums in `FreeAlgebra R (Fin n)`. -/
@[simp, grind =]
theorem polyWeightEntry_sum {ι : Type*} (u : Fin n → UpperTriangularAlg R m) (s : Finset ι)
    (f : ι → FreeAlgebra R (Fin n)) (α β : Fin m) (r : ℕ) :
    polyWeightEntry u (∑ i ∈ s, f i) α β r = ∑ i ∈ s, polyWeightEntry u (f i) α β r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, polyWeightEntry_add, ih, Finset.sum_insert ha]

/-- On a generator word monomial `(w.map (FreeAlgebra.ι R)).prod`, `polyWeightEntry` equals
`wordWeightEntry`. -/
@[simp, grind =]
theorem polyWeightEntry_list_prod_map_ι (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α β : Fin m) (r : ℕ) :
    polyWeightEntry u ((w.map (FreeAlgebra.ι R)).prod) α β r = wordWeightEntry u w α β r := by
  simp [polyWeightEntry, wordWeightEntry]

/-- Expansion of `polyWeightEntry` over the word support of `p`. -/
theorem polyWeightEntry_eq_sum_wordCoeff (u : Fin n → UpperTriangularAlg R m)
    (p : FreeAlgebra R (Fin n)) (α β : Fin m) (r : ℕ) :
    polyWeightEntry u p α β r =
      ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.support,
        wordCoeff p w * wordWeightEntry u w.toList α β r := by
  conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι p]
  simp

/-- `polyWeightEntry u p α β r` vanishes whenever `(β : ℕ) < (α : ℕ) + r`. -/
theorem polyWeightEntry_eq_zero_of_lt (u : Fin n → UpperTriangularAlg R m)
    (p : FreeAlgebra R (Fin n)) {α β : Fin m} {r : ℕ} (h : (β : ℕ) < (α : ℕ) + r) :
    polyWeightEntry u p α β r = 0 := by
  rw [polyWeightEntry_def, strictChains_eq_empty_of_lt h, Finset.sum_empty]

/-- If every `mipPoly p idx` of weight `r` vanishes, then `polyWeightEntry u p α β r = 0`. -/
theorem polyWeightEntry_eq_zero_of_mipPoly_eq_zero (u : Fin n → UpperTriangularAlg R m)
    {p : FreeAlgebra R (Fin n)} {α β : Fin m} {r : ℕ}
    (h : ∀ idx : Fin r → Fin n, mipPoly p idx = 0) : polyWeightEntry u p α β r = 0 := by
  rw [polyWeightEntry_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun idx _ ↦ by simp [h idx]

/-- The diagonal-entry vector `i ↦ (u i)_{α, α}` extracted from an upper-triangular tuple `u`. -/
def diagVec (u : Fin n → UpperTriangularAlg R m) (α : Fin m) : Fin n → R :=
  fun i ↦ (u i : Matrix (Fin m) (Fin m) R) α α

/-- Definitional evaluation of `diagVec`. -/
@[simp, grind =]
theorem diagVec_apply (u : Fin n → UpperTriangularAlg R m) (α : Fin m) (i : Fin n) :
    diagVec u α i = (u i : Matrix (Fin m) (Fin m) R) α α := by rfl

private def diagAlgHom (α : Fin m) :
    UpperTriangularAlg R m →ₐ[R] R where
  toFun A := (A : Matrix (Fin m) (Fin m) R) α α
  map_one' := by simp
  map_mul' A B := by
    change ((A : Matrix (Fin m) (Fin m) R) * (B : Matrix (Fin m) (Fin m) R)) α α = _
    rw [Matrix.mul_apply, Finset.sum_eq_single α]
    · intro k _ hk; rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [(Matrix.mem_blockTriangularSubalgebra.mp A.2) hlt, zero_mul]
      · rw [(Matrix.mem_blockTriangularSubalgebra.mp B.2) hgt, mul_zero]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    change (algebraMap R (Matrix (Fin m) (Fin m) R) r) α α = r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]

/-- The `(α, α)` diagonal entry of `FreeAlgebra.lift R u p` is `FreeAlgebra.lift R (diagVec u α)
p`. -/
theorem lift_apply_diag (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    (α : Fin m) :
    (FreeAlgebra.lift R u p : Matrix (Fin m) (Fin m) R) α α =
      FreeAlgebra.lift R (diagVec u α) p := by
  have hcomp : (diagAlgHom α).comp (FreeAlgebra.lift R u) = FreeAlgebra.lift R (diagVec u α) := by
    ext i; simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]; rfl
  exact DFunLike.congr_fun hcomp p

/-- Full-range weight expansion for any `(α, β)` entry of `FreeAlgebra.lift R u p`. -/
theorem lift_apply_eq_sum_range (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    (α β : Fin m) :
    (FreeAlgebra.lift R u p : Matrix (Fin m) (Fin m) R) α β =
      ∑ r ∈ Finset.range m, polyWeightEntry u p α β r := by
  conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι p]
  change ((UpperTriangularAlg R m).val (FreeAlgebra.lift R u _)) α β = _
  rw [map_sum, map_sum, Matrix.sum_apply]
  have hterm : ∀ w : FreeMonoid (Fin n),
      ((UpperTriangularAlg R m).val
        (FreeAlgebra.lift R u (wordCoeff p w • (w.toList.map (FreeAlgebra.ι R)).prod))) α β =
      wordCoeff p w * ∑ r ∈ Finset.range m, wordWeightEntry u w.toList α β r := by
    intro w
    rw [map_smul, map_smul, Matrix.smul_apply, smul_eq_mul, map_list_prod, List.map_map]
    have hcomp : FreeAlgebra.lift R u ∘ FreeAlgebra.ι R = u := by ext i; simp
    rw [hcomp]
    exact congrArg (wordCoeff p w * ·) (list_prod_map_apply_eq_sum_range u w.toList α β)
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (polyWeightEntry_eq_sum_wordCoeff u p α β r).symm

/-- **Polynomial entry expansion** (`\label{prop:polyEntry}`, `sec_poly_and_power.tex`): for
`α < β`, `(FreeAlgebra.lift R u p) α β` sums `polyWeightEntry u p α β r` over `1 ≤ r ≤ β - α`. -/
theorem lift_apply_eq_sum_polyWeightEntry (u : Fin n → UpperTriangularAlg R m)
    (p : FreeAlgebra R (Fin n)) {α β : Fin m} (hαβ : α < β) :
    (FreeAlgebra.lift R u p : Matrix (Fin m) (Fin m) R) α β =
      ∑ r ∈ Finset.Icc 1 ((β : ℕ) - (α : ℕ)), polyWeightEntry u p α β r := by
  rw [lift_apply_eq_sum_range]; symm
  refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
    (by have := (Finset.mem_Icc.mp hr).2; have := β.isLt; omega)) fun r _ hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [polyWeightEntry_def, strictChains_zero_of_ne (ne_of_lt hαβ), Finset.sum_empty]
  · exact polyWeightEntry_eq_zero_of_lt u p (by omega)

/-- If `u₁, u₂` share diagonal entries and agree on all strictly upper-triangular entries of gap
`< β - α`, then their weight-`r` components at `(α, β)` agree for every `r ≥ 2`. -/
theorem polyWeightEntry_congr_of_lt_gap {u₁ u₂ : Fin n → UpperTriangularAlg R m}
    (p : FreeAlgebra R (Fin n)) {α β : Fin m} {r : ℕ} (hr : 2 ≤ r)
    (hdiag : ∀ i : Fin n, ∀ a : Fin m,
      (u₁ i : Matrix (Fin m) (Fin m) R) a a = (u₂ i : Matrix (Fin m) (Fin m) R) a a)
    (hoff : ∀ i : Fin n, ∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < (β : ℕ) - (α : ℕ) →
      (u₁ i : Matrix (Fin m) (Fin m) R) a b = (u₂ i : Matrix (Fin m) (Fin m) R) a b) :
    polyWeightEntry u₁ p α β r = polyWeightEntry u₂ p α β r := by
  rw [polyWeightEntry_def, polyWeightEntry_def]
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mem_strictChains_iff] at hη
  congr 1
  · exact congrArg (fun f ↦ MvPolynomial.eval f (mipPoly p idx))
      (funext fun ⟨a, i⟩ ↦ hdiag i (η a))
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hlt : η t.castSucc < η t.succ := hη.1 Fin.castSucc_lt_succ
    have hlo : (α : ℕ) + (t : ℕ) ≤ (η t.castSucc : ℕ) := by
      simpa [hη.2.1] using strictMono_fin_add_le hη.1 t.castSucc
    have hhi : (η t.succ : ℕ) + (r - (t : ℕ) - 1) ≤ (β : ℕ) := by
      simpa [hη.2.2, Fin.val_succ, Nat.sub_sub] using strictMono_fin_sub_le hη.1 t.succ
    exact hoff (idx t) (η t.castSucc) (η t.succ) hlt (by omega)

end MipPoly

section MipPolyRing

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- `mipPoly` commutes with negation over a commutative ring. -/
@[simp, grind =]
theorem mipPoly_neg {r : ℕ} (p : FreeAlgebra R (Fin n)) (idx : Fin r → Fin n) :
    mipPoly (-p) idx = -mipPoly p idx := by rw [← neg_one_smul R p, mipPoly_smul, neg_one_smul]

/-- `mipPoly` commutes with subtraction over a commutative ring. -/
@[simp, grind =]
theorem mipPoly_sub {r : ℕ} (p q : FreeAlgebra R (Fin n)) (idx : Fin r → Fin n) :
    mipPoly (p - q) idx = mipPoly p idx - mipPoly q idx := by
  rw [sub_eq_add_neg, mipPoly_add, mipPoly_neg, ← sub_eq_add_neg]

/-- `polyWeightEntry` commutes with negation over a commutative ring. -/
@[simp, grind =]
theorem polyWeightEntry_neg (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    (α β : Fin m) (r : ℕ) : polyWeightEntry u (-p) α β r = -polyWeightEntry u p α β r := by
  rw [← neg_one_smul R p, polyWeightEntry_smul, neg_one_mul]

/-- `polyWeightEntry` commutes with subtraction over a commutative ring. -/
@[simp, grind =]
theorem polyWeightEntry_sub (u : Fin n → UpperTriangularAlg R m) (p q : FreeAlgebra R (Fin n))
    (α β : Fin m) (r : ℕ) :
    polyWeightEntry u (p - q) α β r = polyWeightEntry u p α β r - polyWeightEntry u q α β r := by
  rw [sub_eq_add_neg, polyWeightEntry_add, polyWeightEntry_neg, ← sub_eq_add_neg]

end MipPolyRing

/-! ### 4. Superdiagonal extraction, identity vanishing, and filtration containment -/

section BridgeSemiring

variable {R : Type*} [CommSemiring R] {n r : ℕ}

/-- The test tuple `superdiagTuple v idx c : Fin n → UpperTriangularAlg R (r + 1)` with diagonal
entries `v a i`, single-step superdiagonal entries `c t` on `i = idx t`, and zeros elsewhere. -/
def superdiagTuple (v : Fin (r + 1) → Fin n → R) (idx : Fin r → Fin n) (c : Fin r → R) :
    Fin n → UpperTriangularAlg R (r + 1) :=
  fun i ↦
    ⟨Matrix.of fun a b ↦
      if a = b then v a i
      else if h : (b : ℕ) = (a : ℕ) + 1 then
        if i = idx ⟨a.val, by omega⟩ then c ⟨a.val, by omega⟩ else 0
      else 0,
    by
      intro a b hab; change b < a at hab
      have hne : a ≠ b := ne_of_gt hab; have hns : ¬ (b : ℕ) = (a : ℕ) + 1 := by omega
      simp [hne, hns]⟩

/-- Diagonal entries of `superdiagTuple v idx c`. -/
@[simp, grind =]
theorem superdiagTuple_apply_diag (v : Fin (r + 1) → Fin n → R) (idx : Fin r → Fin n)
    (c : Fin r → R) (i : Fin n) (a : Fin (r + 1)) :
    (superdiagTuple v idx c i : Matrix (Fin (r + 1)) (Fin (r + 1)) R) a a = v a i := by
  simp [superdiagTuple]

/-- First-superdiagonal entries of `superdiagTuple v idx c`. -/
@[simp, grind =]
theorem superdiagTuple_apply_succ (v : Fin (r + 1) → Fin n → R) (idx : Fin r → Fin n)
    (c : Fin r → R) (i : Fin n) (t : Fin r) :
    (superdiagTuple v idx c i : Matrix (Fin (r + 1)) (Fin (r + 1)) R) t.castSucc t.succ =
      if i = idx t then c t else 0 := by
  have hne : t.castSucc ≠ t.succ := ne_of_lt Fin.castSucc_lt_succ; simp [superdiagTuple, hne]

/-- Entries of `superdiagTuple v idx c` strictly above the first superdiagonal vanish. -/
theorem superdiagTuple_apply_of_add_two_le (v : Fin (r + 1) → Fin n → R) (idx : Fin r → Fin n)
    (c : Fin r → R) (i : Fin n) {a b : Fin (r + 1)} (h : (a : ℕ) + 2 ≤ (b : ℕ)) :
    (superdiagTuple v idx c i : Matrix (Fin (r + 1)) (Fin (r + 1)) R) a b = 0 := by
  have hne : a ≠ b := fun heq ↦ by subst heq; omega
  have hns : ¬ (b : ℕ) = (a : ℕ) + 1 := by omega
  simp [superdiagTuple, hne, hns]

/-- **Corner extraction lemma**: evaluating `p` at `superdiagTuple v idx c` produces
`MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) * ∏ t, c t` at `(0, Fin.last r)`. -/
theorem lift_superdiagTuple_corner (v : Fin (r + 1) → Fin n → R) (idx : Fin r → Fin n)
    (c : Fin r → R) (p : FreeAlgebra R (Fin n)) :
    (FreeAlgebra.lift R (superdiagTuple v idx c) p :
        Matrix (Fin (r + 1)) (Fin (r + 1)) R) 0 (Fin.last r) =
      MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) * ∏ t : Fin r, c t := by
  rw [lift_apply_eq_sum_range, Finset.sum_eq_single r]
  · rw [polyWeightEntry_def, strictChains_eq_singleton_of_add (by simp), Finset.sum_singleton]
    have hη_id : (fun t : Fin (r + 1) ↦
          (⟨((0 : Fin (r + 1)) : ℕ) + (t : ℕ), by have := t.isLt; simp; omega⟩ : Fin (r + 1))) =
        id := funext fun t ↦ Fin.ext (by simp)
    rw [hη_id]; simp only [id_eq]; rw [Finset.sum_eq_single idx]
    · have hv : (fun q : Fin (r + 1) × Fin n ↦
          (superdiagTuple v idx c q.2 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) q.1 q.1) =
          Function.uncurry v := funext fun ⟨a, i⟩ ↦ by simp
      rw [hv]; congr 1; exact Finset.prod_congr rfl fun t _ ↦ by simp
    · intro idx' _ hne
      have hex : ∃ t : Fin r, idx' t ≠ idx t := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), mul_zero]
    · intro hidx; exact absurd (Finset.mem_univ idx) hidx
  · intro r' hr' hne
    have hlt : r' < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')) hne
    rw [polyWeightEntry_def]
    refine Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun idx' _ ↦ ?_
    rw [mem_strictChains_iff] at hη
    have hex_jump : ∃ t : Fin r', (η t.castSucc : ℕ) + 2 ≤ (η t.succ : ℕ) := by
      by_contra hall; push Not at hall
      have hstep : ∀ t : Fin (r' + 1), (η t : ℕ) ≤ (t : ℕ) := fun t ↦ by
        induction t using Fin.induction with
        | zero => simp [hη.2.1]
        | succ k ih =>
          have hk := hall k; simp only [Fin.val_castSucc, Fin.val_succ] at hk ih ⊢; omega
      have hlast := hstep (Fin.last r'); rw [hη.2.2, Fin.val_last, Fin.val_last] at hlast; omega
    obtain ⟨t, ht⟩ := hex_jump
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (superdiagTuple_apply_of_add_two_le v idx c _ ht),
      mul_zero]
  · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr

/-- Evaluating `mipPoly p idx` at weight `0` equals `FreeAlgebra.lift R (v 0) p`. -/
@[simp]
theorem eval_mipPoly_zero (v : Fin 1 → Fin n → R) (p : FreeAlgebra R (Fin n))
    (idx : Fin 0 → Fin n) :
    MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) = FreeAlgebra.lift R (v 0) p := by
  have h := lift_superdiagTuple_corner v idx Fin.elim0 p
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.last_zero] at h
  rw [← h, lift_apply_diag]
  exact congrArg (fun f ↦ FreeAlgebra.lift R f p) (funext fun i ↦ by simp)

end BridgeSemiring

section BridgeRing

variable {R : Type*} [CommRing R] {n m t r : ℕ}

/-- If a zero-constant-term polynomial `p` satisfies `T_t(R)`, then every `mipPoly p idx` of weight
`r < t` evaluates to `0` at every tuple `v : Fin (r + 1) → Fin n → R`. -/
theorem eval_mipPoly_eq_zero_of_satisfiesPoly {p : FreeAlgebra R (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p) (hrt : r < t)
    (idx : Fin r → Fin n) (v : Fin (r + 1) → Fin n → R) :
    MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) = 0 := by
  have hsat' : Algebra.SatisfiesPoly R (UpperTriangularAlg R (r + 1)) p :=
    satisfiesPoly_upperTriangular_of_le_of_hasZeroConstTerm hrt hp hsat
  have hzero := congrArg
    (fun M : UpperTriangularAlg R (r + 1) ↦
      (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) 0 (Fin.last r))
    (hsat' (superdiagTuple v idx fun _ ↦ 1))
  rw [lift_superdiagTuple_corner] at hzero; simpa using hzero

/-- If `p` has zero constant term and satisfies `T_t(R)`, then `polyWeightEntry u p α β r = 0` for
every `r < t`. -/
theorem polyWeightEntry_eq_zero_of_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p)
    (hrt : r < t) (u : Fin n → UpperTriangularAlg R m) (α β : Fin m) :
    polyWeightEntry u p α β r = 0 := by
  rw [polyWeightEntry_def]
  refine Finset.sum_eq_zero fun η _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
  have heval := eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat hrt idx
    (fun a i ↦ (u i : Matrix (Fin m) (Fin m) R) (η a) (η a))
  have hfun : (fun q : Fin (r + 1) × Fin n ↦
      (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1)) =
      Function.uncurry (fun a i ↦ (u i : Matrix (Fin m) (Fin m) R) (η a) (η a)) := rfl
  rw [hfun, heval, zero_mul]

/-- If `p` has zero constant term and satisfies `T_t(R)` (`1 ≤ t`), then every evaluation of `p`
on `T_m(R)` lies in `Matrix.upperTriangularFilter R m (t - 1)`. -/
theorem lift_mem_upperTriangularFilter_of_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p)
    (u : Fin n → UpperTriangularAlg R m) :
    FreeAlgebra.lift R u p ∈ Matrix.upperTriangularFilter R m (t - 1) := by
  rw [Matrix.mem_upperTriangularFilter_iff]
  intro α β hαβ; rw [lift_apply_eq_sum_range]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases lt_or_ge r t with hrt | htr
  · exact polyWeightEntry_eq_zero_of_satisfiesPoly hp hsat hrt u α β
  · exact polyWeightEntry_eq_zero_of_lt u p (by omega)

/-- Under the hypotheses of `lift_mem_upperTriangularFilter_of_satisfiesPoly`, `polyImage m p` is
contained in `Matrix.upperTriangularFilter R m (t - 1)`. -/
theorem polyImage_subset_upperTriangularFilter_of_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p) :
    polyImage m p ⊆ (Matrix.upperTriangularFilter R m (t - 1) : Set (UpperTriangularAlg R m)) :=
  fun _ ⟨u, hu⟩ ↦ hu ▸ lift_mem_upperTriangularFilter_of_satisfiesPoly hp ht hsat u

/-- If `p` has zero constant term and satisfies `T_t(R)` (`1 ≤ t`), then for `α < β` the `(α, β)`
entry of `lift R u p` sums `polyWeightEntry` starting at weight `t`. -/
theorem lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p)
    (u : Fin n → UpperTriangularAlg R m) {α β : Fin m} (hαβ : α < β) :
    (FreeAlgebra.lift R u p : Matrix (Fin m) (Fin m) R) α β =
      ∑ r ∈ Finset.Icc t ((β : ℕ) - (α : ℕ)), polyWeightEntry u p α β r := by
  rw [lift_apply_eq_sum_polyWeightEntry u p hαβ]; symm
  refine Finset.sum_subset (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; exact ⟨ht.trans hr.1, hr.2⟩)
    fun r hr hnot ↦ by
      rw [Finset.mem_Icc] at hr hnot
      exact polyWeightEntry_eq_zero_of_satisfiesPoly hp hsat (by omega) u α β

/-- **Leading superdiagonal formula**: when `p` satisfies `T_t(R)` (`1 ≤ t`, zero constant term)
and `(β : ℕ) = (α : ℕ) + t`, only the consecutive chain `s ↦ α + s` contributes to `(α, β)`. -/
theorem lift_apply_add_eq_sum_mipPoly_of_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p)
    (u : Fin n → UpperTriangularAlg R m) {α β : Fin m} (hαβ : (β : ℕ) = (α : ℕ) + t) :
    (FreeAlgebra.lift R u p : Matrix (Fin m) (Fin m) R) α β =
      let η : Fin (t + 1) → Fin m := fun s ↦ ⟨(α : ℕ) + (s : ℕ), by omega⟩
      ∑ idx : Fin t → Fin n,
        MvPolynomial.eval
          (fun q : Fin (t + 1) × Fin n ↦
            (u q.2 : Matrix (Fin m) (Fin m) R) (η q.1) (η q.1))
          (mipPoly p idx) *
        ∏ s : Fin t, (u (idx s) : Matrix (Fin m) (Fin m) R) (η s.castSucc) (η s.succ) := by
  have hlt : α < β := Fin.mk_lt_mk.mpr (by omega)
  rw [lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp ht hsat u hlt]
  have hsub : (β : ℕ) - (α : ℕ) = t := by omega
  rw [hsub, Finset.Icc_self, Finset.sum_singleton, polyWeightEntry_def,
    strictChains_eq_singleton_of_add hαβ, Finset.sum_singleton]

/-- If `p` has zero constant term, satisfies `T_t(R)` (`1 ≤ t`), and fails to satisfy `T_{t+1}(R)`,
then some weight-`t` multi-index polynomial `mipPoly p idx` takes a nonzero value on `R`. -/
theorem exists_eval_mipPoly_ne_zero_of_not_satisfiesPoly {p : FreeAlgebra R (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly R (UpperTriangularAlg R t) p)
    (hnot : ¬ Algebra.SatisfiesPoly R (UpperTriangularAlg R (t + 1)) p) :
    ∃ (idx : Fin t → Fin n) (v : Fin (t + 1) → Fin n → R),
      MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) ≠ 0 := by
  rw [Algebra.satisfiesPoly_iff] at hnot; push Not at hnot; obtain ⟨u, hu⟩ := hnot
  have hfilt := Matrix.mem_upperTriangularFilter_iff.mp
    (lift_mem_upperTriangularFilter_of_satisfiesPoly hp ht hsat u)
  have hcorner : (FreeAlgebra.lift R u p : Matrix (Fin (t + 1)) (Fin (t + 1)) R) 0 (Fin.last t) ≠
      0 := by
    intro h0; apply hu; apply Subtype.ext; ext α β
    by_cases h0t : α = 0 ∧ β = Fin.last t
    · rcases h0t with ⟨rfl, rfl⟩; exact h0
    · refine hfilt α β ?_
      have hα := α.isLt; have hβ := β.isLt
      have hne : ¬ ((α : ℕ) = 0 ∧ (β : ℕ) = t) := fun h ↦
        h0t ⟨Fin.ext h.1, Fin.ext (by simpa using h.2)⟩
      omega
  rw [lift_apply_add_eq_sum_mipPoly_of_satisfiesPoly hp ht hsat u (by simp)] at hcorner
  obtain ⟨idx, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcorner
  refine ⟨idx, fun a i ↦ (u i : Matrix (Fin (t + 1)) (Fin (t + 1)) R) a a, fun heval ↦ hterm ?_⟩
  have hfun : (fun q : Fin (t + 1) × Fin n ↦
      (u q.2 : Matrix (Fin (t + 1)) (Fin (t + 1)) R)
        ⟨((0 : Fin (t + 1)) : ℕ) + (q.1 : ℕ), by have := q.1.isLt; simp; omega⟩
        ⟨((0 : Fin (t + 1)) : ℕ) + (q.1 : ℕ), by have := q.1.isLt; simp; omega⟩) =
      Function.uncurry (fun a i ↦ (u i : Matrix (Fin (t + 1)) (Fin (t + 1)) R) a a) :=
    funext fun ⟨a, i⟩ ↦ by simp
  rw [hfun, heval, zero_mul]

end BridgeRing

section BridgeField

variable {K : Type*} [Field K] {n t r : ℕ}

/-- Over an infinite field `K`, if a zero-constant-term polynomial `p` satisfies `T_t(K)`, then
`mipPoly p idx = 0` for every weight `r < t` and every `idx : Fin r → Fin n`. -/
theorem mipPoly_eq_zero_of_satisfiesPoly [Infinite K] {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    (hrt : r < t) (idx : Fin r → Fin n) : mipPoly p idx = 0 := by
  apply MvPolynomial.funext; intro x; rw [map_zero]
  exact eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat hrt idx (fun a i ↦ x (a, i))

/-- If a zero-constant-term polynomial `p` over `K` has positive order `t ≥ 1`, then some
weight-`t` multi-index polynomial `mipPoly p idx` evaluates to a nonzero scalar. -/
theorem exists_eval_mipPoly_ne_zero_of_hasPolyOrder {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t) (hord : HasPolyOrder K p t) :
    ∃ (idx : Fin t → Fin n) (v : Fin (t + 1) → Fin n → K),
      MvPolynomial.eval (Function.uncurry v) (mipPoly p idx) ≠ 0 := by
  rcases hord with ⟨rfl, _⟩ | ⟨_, hsat, hnot⟩
  · omega
  · exact exists_eval_mipPoly_ne_zero_of_not_satisfiesPoly hp ht hsat hnot

/-- If a zero-constant-term polynomial `p` over `K` has positive order `t ≥ 1`, then some
weight-`t` multi-index polynomial `mipPoly p idx` is nonzero. -/
theorem exists_mipPoly_ne_zero_of_hasPolyOrder {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (ht : 1 ≤ t) (hord : HasPolyOrder K p t) :
    ∃ idx : Fin t → Fin n, mipPoly p idx ≠ 0 := by
  obtain ⟨idx, v, hv⟩ := exists_eval_mipPoly_ne_zero_of_hasPolyOrder hp ht hord
  exact ⟨idx, fun h0 ↦ hv (by simp [h0])⟩

/-- Over an infinite field `K`, a zero-constant-term polynomial `p` is a polynomial identity of
`T_t(K)` iff `mipPoly p idx = 0` for all weights `r < t` and `idx : Fin r → Fin n`. -/
theorem satisfiesPoly_upperTriangular_iff_forall_mipPoly_eq_zero [Infinite K]
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) :
    Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p ↔
      ∀ r < t, ∀ idx : Fin r → Fin n, mipPoly p idx = 0 := by
  refine ⟨fun hsat r hrt idx ↦ mipPoly_eq_zero_of_satisfiesPoly hp hsat hrt idx, fun hall u ↦ ?_⟩
  apply Subtype.ext; ext α β; rw [lift_apply_eq_sum_range]
  exact Finset.sum_eq_zero fun r hr ↦
    polyWeightEntry_eq_zero_of_mipPoly_eq_zero u (hall r (Finset.mem_range.mp hr))

end BridgeField

end Papers.arxiv_2206_08827
