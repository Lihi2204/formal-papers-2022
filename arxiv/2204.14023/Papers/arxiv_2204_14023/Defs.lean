module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Int.ModEq

import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Generalized $k_t$-Dyck Paths and Prefix Heights

This module formalizes $k_t$-Dyck paths of length $(k + 1)n$ from `arXiv:2204.14023v1` under
standard Lean axioms. A $k_t$-Dyck path starts at $(0, 0)$, ends at $((k + 1)n, 0)$, consists of
$kn$ up-steps $(1, 1)$ (`DyckStep.U`) and $n$ down-steps $(1, -k)$ (`DyckStep.D`), and stays
weakly above the horizontal line $y = -t$. We establish prefix height formulas, congruence of
vertex heights modulo $k$ to prefix up-step counts, canonical inhabitants (`empty`, `topArch`),
boundary relaxation (`ofLe`), and the specialization at $(k, t) = (1, 0)$ to Mathlib's `DyckWord`.

## Main declarations

- `Papers.arxiv_2204_14023.GenDyckPath.stepDisplacement`: vertical displacement (`+1` on `.U`,
  `-k` on `.D`).
- `Papers.arxiv_2204_14023.GenDyckPath`: carrier structure for $k_t$-Dyck paths of length
  $(k + 1)n$ staying weakly above $y = -t$.
- `Papers.arxiv_2204_14023.GenDyckPath.height`, `Papers.arxiv_2204_14023.GenDyckPath.step`,
  `Papers.arxiv_2204_14023.GenDyckPath.height_eq_count_up_sub`,
  `Papers.arxiv_2204_14023.GenDyckPath.height_modEq_count_up`: prefix heights, indexed step
  lookup, and congruence of height modulo $k$ to prefix up-step count.
- `Papers.arxiv_2204_14023.GenDyckPath.empty`, `Papers.arxiv_2204_14023.GenDyckPath.topArch`,
  `Papers.arxiv_2204_14023.GenDyckPath.ofLe`: canonical paths and monotone inclusion in $t$.
- `Papers.arxiv_2204_14023.GenDyckPath.equivDyckWord`: bijection at $(k, t) = (1, 0)$ with
  classical `DyckWord`s of semilength $n$.

## Source correspondence

- `modk.tex` (lines 111–115 and 129–133, $k$-Dyck and $k_t$-Dyck
  paths): `GenDyckPath.stepDisplacement`, `GenDyckPath`, `GenDyckPath.height`,
  `GenDyckPath.equivDyckWord`.
- `modk.tex` (lines 258–259, congruence of height modulo $k$ to
  preceding up-steps): `GenDyckPath.height_modEq_count_up`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14023

/-! ### Step displacement and generalized Dyck path carrier -/

/-- Vertical displacement of a step in a generalized $k$-Dyck path: `+1` for an up-step `(1, 1)`
(`DyckStep.U`) and `-k` for a down-step `(1, -k)` (`DyckStep.D`). -/
def GenDyckPath.stepDisplacement (k : ℕ) : DyckStep → ℤ
  | .U => 1
  | .D => -(k : ℤ)

/-- A $k_t$-Dyck path of length $(k + 1)n$: a lattice path from `(0, 0)` to `((k + 1) * n, 0)`
consisting of `k * n` up-steps `(1, 1)` and `n` down-steps `(1, -k)` that stays weakly above the
horizontal line `y = -t`. -/
@[ext]
structure GenDyckPath (k t n : ℕ) where
  /-- Sequence of up-steps `(1, 1)` (`DyckStep.U`) and down-steps `(1, -k)` (`DyckStep.D`). -/
  steps : List DyckStep
  /-- Exact count of `k * n` up-steps `(1, 1)`. -/
  count_up : steps.count .U = k * n
  /-- Exact count of `n` down-steps `(1, -k)`. -/
  count_down : steps.count .D = n
  /-- Every vertex along the path stays weakly above `y = -t`. -/
  height_ge : ∀ m ≤ steps.length,
    -(t : ℤ) ≤ ((steps.take m).map (GenDyckPath.stepDisplacement k)).sum
  deriving DecidableEq

namespace GenDyckPath

theorem stepDisplacement_def (k : ℕ) (s : DyckStep) :
    stepDisplacement k s = match s with | .U => 1 | .D => -(k : ℤ) := by rfl

@[simp, grind =]
theorem stepDisplacement_U (k : ℕ) : stepDisplacement k .U = 1 := by rfl

@[simp, grind =]
theorem stepDisplacement_D (k : ℕ) : stepDisplacement k .D = -(k : ℤ) := by rfl

/-- Total vertical displacement of an arbitrary step list in terms of its `.U` and `.D` counts. -/
theorem sum_map_stepDisplacement (k : ℕ) (l : List DyckStep) :
    (l.map (stepDisplacement k)).sum = (l.count .U : ℤ) - (k : ℤ) * (l.count .D : ℤ) := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    cases s <;> simp [ih] <;> ring

private lemma take_succ_eq_append_getElem (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

section Basic

variable {k t n : ℕ}

/-- Height ($y$-coordinate) of the vertex of `p` after `m` steps (equal to `0` once `m` reaches or
exceeds `(k + 1) * n`). -/
def height (p : GenDyckPath k t n) (m : ℕ) : ℤ :=
  ((p.steps.take m).map (stepDisplacement k)).sum

theorem height_def (p : GenDyckPath k t n) (m : ℕ) :
    p.height m = ((p.steps.take m).map (stepDisplacement k)).sum := by rfl

/-- Every $k_t$-Dyck path with parameter `n` has total step length `(k + 1) * n`. -/
@[simp, grind =]
theorem length_steps (p : GenDyckPath k t n) : p.steps.length = (k + 1) * n := by
  rw [← List.count_U_add_count_D p.steps, p.count_up, p.count_down]
  ring

@[simp, grind =]
theorem height_zero (p : GenDyckPath k t n) : p.height 0 = 0 := by
  simp [height]

/-- Height of `p` after `m` steps expressed in terms of prefix counts of up-steps and
down-steps. -/
theorem height_eq_count_up_sub (p : GenDyckPath k t n) (m : ℕ) :
    p.height m = ((p.steps.take m).count .U : ℤ) - (k : ℤ) * ((p.steps.take m).count .D : ℤ) := by
  exact sum_map_stepDisplacement k (p.steps.take m)

/-- Every $k_t$-Dyck path returns to height `0` at its right endpoint `((k + 1) * n, 0)`. -/
@[simp, grind =]
theorem height_final (p : GenDyckPath k t n) : p.height ((k + 1) * n) = 0 := by
  rw [height_eq_count_up_sub, ← p.length_steps, List.take_length, p.count_up, p.count_down]
  push_cast
  ring

/-- For `m ≥ (k + 1) * n`, `List.take m` takes the entire step sequence so the height is `0`. -/
theorem height_eq_zero_of_le (p : GenDyckPath k t n) {m : ℕ} (hm : (k + 1) * n ≤ m) :
    p.height m = 0 := by
  have htake : p.steps.take m = p.steps := List.take_of_length_le (by rw [p.length_steps]; exact hm)
  rw [height_def, htake, ← List.take_length (l := p.steps), p.length_steps, ← height_def,
    height_final]

/-- Every prefix height of `p` (for arbitrary `m : ℕ`) is bounded below by `-t`. -/
theorem neg_t_le_height (p : GenDyckPath k t n) (m : ℕ) : -(t : ℤ) ≤ p.height m := by
  by_cases hm : m ≤ p.steps.length
  · exact p.height_ge m hm
  · rw [height_eq_zero_of_le p (by rw [← p.length_steps]; omega)]
    omega

/-- The `idx`-th step of `p` (`0`-indexed in `Fin ((k + 1) * n)`). -/
def step (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) : DyckStep :=
  p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt)

theorem step_def (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.step idx = p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt) := by rfl

@[simp, grind =]
theorem step_apply (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.step idx = p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt) := by rfl

/-- Stepping from vertex `idx` to `idx + 1` changes height by `stepDisplacement k (p.step idx)`. -/
theorem height_succ (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.height (idx.val + 1) = p.height idx.val + stepDisplacement k (p.step idx) := by
  have hlt : idx.val < p.steps.length := by rw [p.length_steps]; exact idx.isLt
  rw [height_def, height_def, take_succ_eq_append_getElem p.steps hlt]
  simp

/-- Stepping from vertex `i < p.steps.length` to `i + 1` changes height by
`stepDisplacement k p.steps[i]`. -/
theorem height_succ_of_lt (p : GenDyckPath k t n) {i : ℕ} (hi : i < (k + 1) * n) :
    p.height (i + 1) = p.height i +
      stepDisplacement k (p.steps[i]'(by rw [p.length_steps]; exact hi)) := by
  exact p.height_succ ⟨i, hi⟩

/-- Down-steps `(1, -k)` contribute `0` modulo `k`, so the height after `m` steps is congruent
modulo `k` to the number of up-steps among the first `m` steps. -/
theorem height_modEq_count_up (p : GenDyckPath k t n) (m : ℕ) :
    p.height m ≡ ((p.steps.take m).count .U : ℤ) [ZMOD (k : ℤ)] := by
  rw [height_eq_count_up_sub, Int.modEq_iff_dvd]
  exact ⟨(p.steps.take m).count .D, by ring⟩

end Basic

/-! ### Canonical inhabitants, boundary monotonicity, and classical Dyck specialization -/

/-- The unique empty $k_t$-Dyck path of length `0` (`n = 0`). -/
def empty (k t : ℕ) : GenDyckPath k t 0 where
  steps := []
  count_up := by simp
  count_down := by simp
  height_ge := by intro m _; simp

@[simp, grind =]
theorem steps_empty (k t : ℕ) : (empty k t).steps = [] := by rfl

/-- There is a unique $k_t$-Dyck path when `n = 0`. -/
instance instUniqueZero (k t : ℕ) : Unique (GenDyckPath k t 0) where
  default := empty k t
  uniq p := by
    ext1
    have hlen := p.length_steps
    simp only [mul_zero, List.length_eq_zero_iff] at hlen
    simp [hlen]

/-- The top-arch $k_t$-Dyck path taking all `k * n` up-steps followed by all `n` down-steps,
staying non-negative throughout. -/
def topArch (k t n : ℕ) : GenDyckPath k t n where
  steps := List.replicate (k * n) .U ++ List.replicate n .D
  count_up := by simp [List.count_replicate]
  count_down := by simp [List.count_replicate]
  height_ge m hm := by
    rw [sum_map_stepDisplacement]
    by_cases h : m ≤ k * n
    · rw [List.take_append_of_le_length (by simp [h]), List.take_replicate, min_eq_left h]
      simp [List.count_replicate]
    · have hle : m - k * n ≤ n := by
        simp only [List.length_append, List.length_replicate] at hm
        omega
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_replicate,
        List.take_replicate, min_eq_left hle]
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
      have hDU : (DyckStep.D == DyckStep.U) = false := rfl
      have hUD : (DyckStep.U == DyckStep.D) = false := rfl
      rw [hDU, hUD]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      have hmul : (k : ℤ) * ((m - k * n : ℕ) : ℤ) ≤ (k : ℤ) * (n : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
      have hk : ((k * n : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) := by push_cast; ring
      linarith

@[simp, grind =]
theorem steps_topArch (k t n : ℕ) :
    (topArch k t n).steps = List.replicate (k * n) .U ++ List.replicate n .D := by rfl

/-- Every `GenDyckPath k t n` type is inhabited via `topArch`. -/
instance instInhabited (k t n : ℕ) : Inhabited (GenDyckPath k t n) := ⟨topArch k t n⟩

/-- Relaxing the lower boundary from `y = -t₁` to `y = -t₂` (`t₁ ≤ t₂`) embeds $k_{t₁}$-Dyck paths
into $k_{t₂}$-Dyck paths. -/
def ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) : GenDyckPath k t₂ n where
  steps := p.steps
  count_up := p.count_up
  count_down := p.count_down
  height_ge m hm := le_trans (by omega) (p.height_ge m hm)

@[simp, grind =]
theorem steps_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) :
    (ofLe h p).steps = p.steps := by rfl

@[simp, grind =]
theorem height_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) (m : ℕ) :
    (ofLe h p).height m = p.height m := by rfl

/-- Inclusion of $k_{t₁}$-Dyck paths into $k_{t₂}$-Dyck paths for `t₁ ≤ t₂` is injective. -/
theorem ofLe_injective {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) :
    Function.Injective (ofLe (k := k) (n := n) h) := by
  intro p₁ p₂ hp
  ext1
  simpa using congrArg GenDyckPath.steps hp

/-- At `(k, t) = (1, 0)`, $1_0$-Dyck paths of length `2 * n` correspond bijectively to Mathlib
`DyckWord`s of semilength `n`. -/
def equivDyckWord (n : ℕ) : GenDyckPath 1 0 n ≃ {w : DyckWord // w.semilength = n} where
  toFun p :=
    ⟨{ toList := p.steps
       count_U_eq_count_D := by rw [p.count_up, p.count_down, one_mul]
       count_D_le_count_U := fun i ↦ by
         have h := p.neg_t_le_height i
         rw [p.height_eq_count_up_sub] at h
         omega },
     by
       change p.steps.count .U = n
       rw [p.count_up, one_mul]⟩
  invFun w :=
    { steps := w.1.toList
      count_up := by
        have h : w.1.toList.count .U = n := w.2
        simpa using h
      count_down := by
        have h : w.1.toList.count .U = n := w.2
        rw [← w.1.count_U_eq_count_D, h]
      height_ge := fun m _ ↦ by
        rw [sum_map_stepDisplacement]
        have h := w.1.count_D_le_count_U m
        omega }
  left_inv p := by ext1; rfl
  right_inv w := by ext1; ext1; rfl

@[simp, grind =]
theorem toList_equivDyckWord (n : ℕ) (p : GenDyckPath 1 0 n) :
    (equivDyckWord n p).1.toList = p.steps := by rfl

@[simp, grind =]
theorem steps_equivDyckWord_symm (n : ℕ) (w : {w : DyckWord // w.semilength = n}) :
    ((equivDyckWord n).symm w).steps = w.1.toList := by rfl

end GenDyckPath

end Papers.arxiv_2204_14023
