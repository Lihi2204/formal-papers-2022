module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason P. Bell and Jeffrey Shallit, "Counterexamples to a Conjecture of Dombi in Additive Number
Theory", arXiv:2212.12473 (2022), https://arxiv.org/abs/2212.12473. Original paper copyright (c)
2022 Jason P. Bell and Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Additive.CompositionCount
public import PaperLib.Computability.AutomaticSequence.RegularSequence

/-!
# Core Definitions for Counterexamples to Dombi's Conjecture (arXiv:2212.12473)

Shared definitions and unfolding lemmas for Jason P. Bell and Jeffrey Shallit, *"Counterexamples
to a Conjecture of Dombi in Additive Number Theory"* (`arXiv:2212.12473`), placed strictly inside
`namespace Papers.arxiv_2212_12473` on top of `Set.compCount`, `TauCeti.DFAO`, and
`TauCeti.LinearRep`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12473

open Set TauCeti

/-- **Dombi's conjecture** (refuted by Bell and Shallit): no co-infinite subset `A ⊆ ℕ` has
eventually increasing (not necessarily strictly) `3`-composition counting sequence
`Set.compCount 3 A`. -/
def DombiConjecture : Prop :=
  ∀ A : Set ℕ, (Set.univ \ A).Infinite → ¬ ∃ N : ℕ, MonotoneOn (compCount 3 A) (Set.Ici N)

/-- Definitional unfolding of `DombiConjecture`. -/
theorem dombiConjecture_def :
    DombiConjecture =
      (∀ A : Set ℕ, (Set.univ \ A).Infinite → ¬ ∃ N : ℕ, MonotoneOn (compCount 3 A) (Set.Ici N)) :=
  rfl

/-- Characterization of `DombiConjecture`. -/
theorem dombiConjecture_iff :
    DombiConjecture ↔
      ∀ A : Set ℕ, (Set.univ \ A).Infinite → ¬ ∃ N : ℕ, MonotoneOn (compCount 3 A) (Set.Ici N) :=
  Iff.rfl

/-- First-difference sequence `compCount k A n - compCount k A (n - 1)` in `ℤ`, using the
convention `compCount k A (-1) = 0` at `n = 0`. -/
noncomputable def compCountDiff (k : ℕ) (A : Set ℕ) (n : ℕ) : ℤ :=
  (compCount k A n : ℤ) - if n = 0 then 0 else (compCount k A (n - 1) : ℤ)

/-- Definitional unfolding of `compCountDiff`. -/
theorem compCountDiff_def (k : ℕ) (A : Set ℕ) (n : ℕ) :
    compCountDiff k A n =
      (compCount k A n : ℤ) - if n = 0 then 0 else (compCount k A (n - 1) : ℤ) :=
  rfl

/-- Value of `compCountDiff` at `0`. -/
@[simp, grind =]
theorem compCountDiff_zero (k : ℕ) (A : Set ℕ) :
    compCountDiff k A 0 = (compCount k A 0 : ℤ) := by
  simp [compCountDiff_def]

/-- Value of `compCountDiff` at `n + 1`. -/
@[simp, grind =]
theorem compCountDiff_succ (k : ℕ) (A : Set ℕ) (n : ℕ) :
    compCountDiff k A (n + 1) = (compCount k A (n + 1) : ℤ) - (compCount k A n : ℤ) := by
  simp [compCountDiff_def]

/-- The explicit forbidden set $F = \{2^{m + 2} - 1 \mid m \in \mathbb{N}\}$
($\{3, 7, 15, \dots\}$). -/
def dombiForbidden : Set ℕ := {n | ∃ m : ℕ, n = 2 ^ (m + 2) - 1}

/-- Definitional unfolding of `dombiForbidden`. -/
theorem dombiForbidden_def :
    dombiForbidden = {n : ℕ | ∃ m : ℕ, n = 2 ^ (m + 2) - 1} := rfl

@[simp, grind =]
theorem mem_dombiForbidden_iff {n : ℕ} :
    n ∈ dombiForbidden ↔ ∃ m : ℕ, n = 2 ^ (m + 2) - 1 := Iff.rfl

/-- The shifted forbidden set $F_0 = \{2^{m + 1} - 1 \mid m \in \mathbb{N}\}$
($\{1, 3, 7, 15, \dots\}$). -/
def dombiForbidden0 : Set ℕ := {n | ∃ m : ℕ, n = 2 ^ (m + 1) - 1}

/-- Definitional unfolding of `dombiForbidden0`. -/
theorem dombiForbidden0_def :
    dombiForbidden0 = {n : ℕ | ∃ m : ℕ, n = 2 ^ (m + 1) - 1} := rfl

/-- Existential membership characterization for `dombiForbidden0`. -/
theorem mem_dombiForbidden0_iff_exists {n : ℕ} :
    n ∈ dombiForbidden0 ↔ ∃ m : ℕ, n = 2 ^ (m + 1) - 1 := Iff.rfl

/-- The explicit co-infinite set $A = \mathbb{N} \setminus F$. -/
def dombiExample : Set ℕ := Set.univ \ dombiForbidden

/-- Definitional unfolding of `dombiExample`. -/
theorem dombiExample_def : dombiExample = Set.univ \ dombiForbidden := rfl

@[simp, grind =]
theorem mem_dombiExample_iff {n : ℕ} : n ∈ dombiExample ↔ n ∉ dombiForbidden := by
  simp [dombiExample_def]

/-- Auxiliary composition count `r(r, F₀, k)` for `k ≥ 0`, extended by `0` on negative
integers. -/
noncomputable def dombiU (r : ℕ) : ℤ → ℕ
  | Int.ofNat n => compCount r dombiForbidden0 n
  | Int.negSucc _ => 0

/-- Definitional unfolding of `dombiU`. -/
theorem dombiU_def (r : ℕ) (k : ℤ) :
    dombiU r k = match k with
      | Int.ofNat n => compCount r dombiForbidden0 n
      | Int.negSucc _ => 0 := rfl

@[simp, grind =]
theorem dombiU_ofNat (r n : ℕ) : dombiU r (n : ℤ) = compCount r dombiForbidden0 n := rfl

@[simp, grind =]
theorem dombiU_negSucc (r n : ℕ) : dombiU r (Int.negSucc n) = 0 := rfl

/-- `dombiU` vanishes on negative integers. -/
theorem dombiU_of_neg {r : ℕ} {k : ℤ} (hk : k < 0) : dombiU r k = 0 := by
  cases k with
  | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl

/-- Exact automatic-error term
$e(n) = d(n) - (n + 1) + 3 \lfloor \log_2(n + 1) \rfloor = 3 + 3 g(n) - h(n) + h(n - 1)$
for $n \ge 1$ and $e(0) = 0$. -/
noncomputable def dombiEFormula (n : ℕ) : ℤ :=
  if n = 0 then 0
  else 3 + 3 * (compCount 2 dombiForbidden n : ℤ) -
    (compCount 3 dombiForbidden n : ℤ) + (compCount 3 dombiForbidden (n - 1) : ℤ)

/-- Definitional unfolding of `dombiEFormula`. -/
theorem dombiEFormula_def (n : ℕ) :
    dombiEFormula n =
      if n = 0 then 0
      else 3 + 3 * (compCount 2 dombiForbidden n : ℤ) -
        (compCount 3 dombiForbidden n : ℤ) + (compCount 3 dombiForbidden (n - 1) : ℤ) := rfl

/-- The exact 28-state base-`2` DFAO computing `dombiEFormula` most significant digit first. -/
def dombiAutE : DFAO (Fin 2) (Fin 28) ℤ where
  step q d :=
    if d = 0 then
      match q.val with
      | 0 => 0  | 1 => 2  | 2 => 4  | 3 => 6  | 4 => 8  | 5 => 10 | 6 => 12
      | 7 => 14 | 8 => 8  | 9 => 16 | 10 => 12 | 11 => 19 | 12 => 12 | 13 => 21
      | 14 => 23 | 15 => 16 | 16 => 12 | 17 => 25 | 18 => 21 | 19 => 23 | 20 => 21
      | 21 => 23 | 22 => 21 | 23 => 23 | 24 => 23 | 25 => 23 | 26 => 23 | 27 => 23 | _ => 23
    else
      match q.val with
      | 0 => 1  | 1 => 3  | 2 => 5  | 3 => 7  | 4 => 9  | 5 => 11 | 6 => 13
      | 7 => 7  | 8 => 15 | 9 => 17 | 10 => 18 | 11 => 11 | 12 => 20 | 13 => 22
      | 14 => 24 | 15 => 17 | 16 => 20 | 17 => 17 | 18 => 22 | 19 => 26 | 20 => 22
      | 21 => 27 | 22 => 22 | 23 => 23 | 24 => 23 | 25 => 27 | 26 => 23 | 27 => 23 | _ => 23
  start := 0
  output q :=
    match q.val with
    | 0 => 0   | 1 => 3   | 2 => 3   | 3 => 3   | 4 => 3   | 5 => 3   | 6 => 6
    | 7 => 3   | 8 => 3   | 9 => 2   | 10 => 10 | 11 => 3  | 12 => 3  | 13 => 0
    | 14 => 9  | 15 => 0  | 16 => 12 | 17 => 3  | 18 => -1 | 19 => 13 | 20 => -3
    | 21 => 9  | 22 => 3  | 23 => 3  | 24 => 0  | 25 => 15 | 26 => -1 | 27 => -3 | _ => -3

@[simp, grind =]
theorem dombiAutE_start : dombiAutE.start = 0 := rfl

/-- Integer numerator matrix $14 \gamma(0)$ of the rank-10 linear representation for `e(n)`. -/
def dombiRepG0Int : Matrix (Fin 10) (Fin 10) ℤ :=
  let vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) (j : Fin 10) : ℤ :=
    match j.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
    | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | _ => a9
  Matrix.of fun i j ↦
    match i.val with
    | 0 => vec 14 0 0 0 0 0 0 0 0 0 j
    | 1 => vec 0 0 14 0 0 0 0 0 0 0 j
    | 2 => vec 0 0 0 0 14 0 0 0 0 0 j
    | 3 => vec 0 0 0 0 0 0 14 0 0 0 j
    | 4 => vec 0 0 0 0 0 0 0 0 14 0 j
    | 5 => vec 0 0 24 (-32) (-19) 24 30 0 (-5) (-8) j
    | 6 => vec 0 0 (-18) 24 (-12) (-18) 2 0 30 6 j
    | 7 => vec 0 0 30 (-26) (-36) 30 20 14 6 (-24) j
    | 8 => vec 0 0 0 0 0 0 0 0 14 0 j
    | 9 => vec 0 0 36 (-48) (-39) 36 38 0 3 (-12) j
    | _ => vec 0 0 36 (-48) (-39) 36 38 0 3 (-12) j

/-- Integer numerator matrix $14 \gamma(1)$ of the rank-10 linear representation for `e(n)`. -/
def dombiRepG1Int : Matrix (Fin 10) (Fin 10) ℤ :=
  let vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) (j : Fin 10) : ℤ :=
    match j.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
    | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | _ => a9
  Matrix.of fun i j ↦
    match i.val with
    | 0 => vec 0 14 0 0 0 0 0 0 0 0 j
    | 1 => vec 0 0 0 14 0 0 0 0 0 0 j
    | 2 => vec 0 0 0 0 0 14 0 0 0 0 j
    | 3 => vec 0 0 0 0 0 0 0 14 0 0 j
    | 4 => vec 0 0 0 0 0 0 0 0 0 14 j
    | 5 => vec 0 0 0 (-14) 0 14 0 14 0 0 j
    | 6 => vec 0 0 (-6) 22 3 (-48) (-4) 14 3 30 j
    | 7 => vec 0 0 0 0 0 0 0 14 0 0 j
    | 8 => vec 0 0 (-12) 16 6 (-12) (-8) 0 6 18 j
    | 9 => vec 0 0 6 (-22) (-3) 6 4 14 (-3) 12 j
    | _ => vec 0 0 6 (-22) (-3) 6 4 14 (-3) 12 j

/-- Output vector `w` of the rank-10 linear representation for `e(n)`. -/
def dombiRepWInt : Fin 10 → ℤ := fun j ↦
  match j.val with
  | 0 => 0 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3
  | 5 => 3 | 6 => 6 | 7 => 3 | 8 => 3 | 9 => 2 | _ => 2

/-- Definitional unfolding of `dombiRepWInt`. -/
theorem dombiRepWInt_def (j : Fin 10) :
    dombiRepWInt j =
      match j.val with
      | 0 => 0 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3
      | 5 => 3 | 6 => 6 | 7 => 3 | 8 => 3 | 9 => 2 | _ => 2 := rfl

/-- Exact rank-`10` rational linear representation `(v, γ, w)` for `dombiEFormula`. -/
def dombiRepE : LinearRep 2 10 ℚ where
  init i := if i = 0 then 1 else 0
  step d := if d = 0 then (1 / 14 : ℚ) • dombiRepG0Int.map Int.cast
    else (1 / 14 : ℚ) • dombiRepG1Int.map Int.cast
  out i := (dombiRepWInt i : ℚ)

/-- Definitional unfolding of `dombiRepE`. -/
theorem dombiRepE_def :
    dombiRepE =
      { init := fun i ↦ if i = 0 then 1 else 0
        step := fun d ↦ if d = 0 then (1 / 14 : ℚ) • dombiRepG0Int.map Int.cast
          else (1 / 14 : ℚ) • dombiRepG1Int.map Int.cast
        out := fun i ↦ (dombiRepWInt i : ℚ) } := rfl

@[simp, grind =]
theorem dombiRepE_init (i : Fin 10) : dombiRepE.init i = if i = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem dombiRepE_step (d : Fin 2) :
    dombiRepE.step d =
      if d = 0 then (1 / 14 : ℚ) • dombiRepG0Int.map Int.cast
      else (1 / 14 : ℚ) • dombiRepG1Int.map Int.cast := rfl

@[simp, grind =]
theorem dombiRepE_out (i : Fin 10) : dombiRepE.out i = (dombiRepWInt i : ℚ) := rfl

end Papers.arxiv_2212_12473

end
