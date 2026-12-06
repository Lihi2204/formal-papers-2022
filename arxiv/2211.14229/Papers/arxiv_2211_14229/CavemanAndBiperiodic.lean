module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.BinaryUlam

import Mathlib.Tactic

/-!
# Caveman Arithmetic, Base `culam` Values, and Biperiodicity Predicates

Formalization of the caveman semiring operations on `Fin 3`, the base values of `culam` at
`y = 0` and `y = 1`, and the biperiodicity predicates `IsBiperiodic` and `IsBiperiodicFun` from
`arXiv:2211.14229` (`namespace Papers.arxiv_2211_14229`).

## Main declarations

* `cavemanAdd`, `cavemanMul`, `cavemanAdd_def`, `cavemanMul_def`, `cavemanAdd_val`,
  `cavemanMul_val`, `cavemanAdd_comm`, `cavemanAdd_assoc`, `cavemanMul_comm`, `cavemanMul_assoc`,
  `cavemanMul_add`, `add_cavemanMul`.
* `culamCount_zero`, `culam_zero`, `culam_one`, `culam_one_eq_if`.
* `IsBiperiodic`, `isBiperiodic_def`, `isBiperiodic_iff`, `IsBiperiodic.add_mul_left`,
  `IsBiperiodic.add_mul_right`, `IsBiperiodic.mod_eq`.
* `IsBiperiodicFun`, `isBiperiodicFun_def`, `isBiperiodicFun_iff`,
  `IsBiperiodicFun.add_mul_left`, `IsBiperiodicFun.add_mul_right`, `IsBiperiodicFun.mod_eq`.

## Source correspondence

* `introduction.tex`.
* `main-thm.tex` (base values in `\label{structure-of-power-two}`).
* `parity.tex` (biperiodicity definitions).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14229

/-! ### Caveman arithmetic -/

/-- Caveman addition on `{0, 1, 2}`: `min (a + b) 2`. -/
def cavemanAdd (a b : Fin 3) : Fin 3 := ⟨min (a.val + b.val) 2, by omega⟩

/-- Caveman multiplication on `{0, 1, 2}`: `min (a * b) 2`. -/
def cavemanMul (a b : Fin 3) : Fin 3 := ⟨min (a.val * b.val) 2, by omega⟩

/-- Definitional expansion of `cavemanAdd`. -/
theorem cavemanAdd_def (a b : Fin 3) : cavemanAdd a b = ⟨min (a.val + b.val) 2, by omega⟩ := rfl

/-- Definitional expansion of `cavemanMul`. -/
theorem cavemanMul_def (a b : Fin 3) : cavemanMul a b = ⟨min (a.val * b.val) 2, by omega⟩ := rfl

/-- Underlying `ℕ` value of `cavemanAdd a b`. -/
@[simp, grind =] theorem cavemanAdd_val (a b : Fin 3) :
    (cavemanAdd a b).val = min (a.val + b.val) 2 := rfl

/-- Underlying `ℕ` value of `cavemanMul a b`. -/
@[simp, grind =] theorem cavemanMul_val (a b : Fin 3) :
    (cavemanMul a b).val = min (a.val * b.val) 2 := rfl

/-- Commutativity of `cavemanAdd`. -/
theorem cavemanAdd_comm (a b : Fin 3) : cavemanAdd a b = cavemanAdd b a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Associativity of `cavemanAdd`. -/
theorem cavemanAdd_assoc (a b c : Fin 3) :
    cavemanAdd (cavemanAdd a b) c = cavemanAdd a (cavemanAdd b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Right identity for `cavemanAdd`. -/
@[simp, grind =] theorem cavemanAdd_zero (a : Fin 3) : cavemanAdd a 0 = a := by
  fin_cases a <;> decide

/-- Left identity for `cavemanAdd`. -/
@[simp, grind =] theorem zero_cavemanAdd (a : Fin 3) : cavemanAdd 0 a = a := by
  fin_cases a <;> decide

/-- Right absorption of `2` for `cavemanAdd`. -/
@[simp, grind =] theorem cavemanAdd_two (a : Fin 3) : cavemanAdd a 2 = 2 := by
  fin_cases a <;> decide

/-- Left absorption of `2` for `cavemanAdd`. -/
@[simp, grind =] theorem two_cavemanAdd (a : Fin 3) : cavemanAdd 2 a = 2 := by
  fin_cases a <;> decide

/-- Commutativity of `cavemanMul`. -/
theorem cavemanMul_comm (a b : Fin 3) : cavemanMul a b = cavemanMul b a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Associativity of `cavemanMul`. -/
theorem cavemanMul_assoc (a b c : Fin 3) :
    cavemanMul (cavemanMul a b) c = cavemanMul a (cavemanMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Right absorption of `0` for `cavemanMul`. -/
@[simp, grind =] theorem cavemanMul_zero (a : Fin 3) : cavemanMul a 0 = 0 := by
  fin_cases a <;> decide

/-- Left absorption of `0` for `cavemanMul`. -/
@[simp, grind =] theorem zero_cavemanMul (a : Fin 3) : cavemanMul 0 a = 0 := by
  fin_cases a <;> decide

/-- Right identity for `cavemanMul`. -/
@[simp, grind =] theorem cavemanMul_one (a : Fin 3) : cavemanMul a 1 = a := by
  fin_cases a <;> decide

/-- Left identity for `cavemanMul`. -/
@[simp, grind =] theorem one_cavemanMul (a : Fin 3) : cavemanMul 1 a = a := by
  fin_cases a <;> decide

/-- Characterization of `cavemanAdd a b = 0`. -/
@[simp, grind =] theorem cavemanAdd_eq_zero_iff {a b : Fin 3} :
    cavemanAdd a b = 0 ↔ a = 0 ∧ b = 0 := by fin_cases a <;> fin_cases b <;> decide

/-- Characterization of `cavemanAdd a b = 1`. -/
@[simp, grind =] theorem cavemanAdd_eq_one_iff {a b : Fin 3} :
    cavemanAdd a b = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Characterization of `cavemanMul a b = 0`. -/
@[simp, grind =] theorem cavemanMul_eq_zero_iff {a b : Fin 3} :
    cavemanMul a b = 0 ↔ a = 0 ∨ b = 0 := by fin_cases a <;> fin_cases b <;> decide

/-- Characterization of `cavemanMul a b = 1`. -/
@[simp, grind =] theorem cavemanMul_eq_one_iff {a b : Fin 3} :
    cavemanMul a b = 1 ↔ a = 1 ∧ b = 1 := by fin_cases a <;> fin_cases b <;> decide

/-- Left distributivity of `cavemanMul` over `cavemanAdd`. -/
theorem cavemanMul_add (a b c : Fin 3) :
    cavemanMul a (cavemanAdd b c) = cavemanAdd (cavemanMul a b) (cavemanMul a c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Right distributivity of `cavemanMul` over `cavemanAdd`. -/
theorem add_cavemanMul (a b c : Fin 3) :
    cavemanMul (cavemanAdd a b) c = cavemanAdd (cavemanMul a c) (cavemanMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Upper bound `cavemanAdd a b ≤ 2`. -/
@[simp] theorem cavemanAdd_le_two (a b : Fin 3) : cavemanAdd a b ≤ 2 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Left monotonicity `a ≤ cavemanAdd a b`. -/
@[simp] theorem le_cavemanAdd_left (a b : Fin 3) : a ≤ cavemanAdd a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Right monotonicity `b ≤ cavemanAdd a b`. -/
@[simp] theorem le_cavemanAdd_right (a b : Fin 3) : b ≤ cavemanAdd a b := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### Base `culam` values -/

/-- Base `culamCount` value at `y = 0`: `culamCount 0 x z = 1` for all `x, z`. -/
@[simp] theorem culamCount_zero (x z : ℕ) : culamCount 0 x z = 1 := by
  have hs : oneOneSplits x 0 z = {0} := by
    ext a; simp only [mem_oneOneSplits_iff, Nat.le_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, by rintro rfl; simp⟩
  rw [culamCount_def, hs, Finset.card_singleton]

/-- Base `culam` value at `y = 0`: `culam 0 x z = 1` for all `x, z`. -/
@[simp] theorem culam_zero (x z : ℕ) : culam 0 x z = 1 := by rw [culam_def]; ext; simp

/-- Base `culam` value at `y = 1`: `culam 1 x z = (x + 1) % 2 + (z + 1) % 2`. -/
theorem culam_one (x z : ℕ) : culam 1 x z = ⟨(x + 1) % 2 + (z + 1) % 2, by omega⟩ := by
  have hs : oneOneSplits x 1 z =
      ((Finset.range 2).filter fun a ↦ (a = 0 ∧ z % 2 = 0) ∨ (a = 1 ∧ x % 2 = 0)) := by
    ext a; simp only [mem_oneOneSplits_iff, Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨ha, hxa, hza⟩; refine ⟨by omega, ?_⟩
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · exact Or.inl ⟨rfl, by simpa [Nat.and_one_is_mod] using hza⟩
      · exact Or.inr ⟨rfl, by simpa [Nat.and_one_is_mod] using hxa⟩
    · rintro ⟨_, ⟨rfl, hz⟩ | ⟨rfl, hx⟩⟩
      · exact ⟨by omega, by simp, by rw [Nat.sub_zero, Nat.land_comm, Nat.and_one_is_mod]; exact hz⟩
      · exact ⟨by omega, by rw [Nat.and_one_is_mod]; exact hx, by simp⟩
  have hcard : (oneOneSplits x 1 z).card = (x + 1) % 2 + (z + 1) % 2 := by
    rw [hs, show Finset.range 2 = insert 0 ({1} : Finset ℕ) from by decide,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;> simp [hx, hz] <;> omega
  have hle : (x + 1) % 2 + (z + 1) % 2 ≤ 2 := by omega
  rw [culam_def]; ext; simp [culamCount_def, hcard, Nat.min_eq_left hle]

/-- Conditional form of `culam 1 x z` by parities of `x` and `z`. -/
theorem culam_one_eq_if (x z : ℕ) :
    culam 1 x z = if x % 2 = 0 then (if z % 2 = 0 then 2 else 1)
      else (if z % 2 = 0 then 1 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    ext <;> simp [culam_one, hx, hz] <;> omega

/-! ### Biperiodicity predicates -/

/-- A subset `S ⊆ ℕ × ℕ` is *biperiodic* with biperiod `(P, Q)` when `0 < P`, `0 < Q`, and
membership in `S` is invariant under shifting by `(P, 0)` and `(0, Q)`. -/
def IsBiperiodic (P Q : ℕ) (S : Set (ℕ × ℕ)) : Prop :=
  0 < P ∧ 0 < Q ∧ ∀ x z, ((x + P, z) ∈ S ↔ (x, z) ∈ S) ∧ ((x, z + Q) ∈ S ↔ (x, z) ∈ S)

/-- Definitional expansion of `IsBiperiodic`. -/
theorem isBiperiodic_def (P Q : ℕ) (S : Set (ℕ × ℕ)) :
    IsBiperiodic P Q S =
      (0 < P ∧ 0 < Q ∧ ∀ x z, ((x + P, z) ∈ S ↔ (x, z) ∈ S) ∧ ((x, z + Q) ∈ S ↔ (x, z) ∈ S)) :=
  rfl

/-- Logical equivalence characterizing `IsBiperiodic`. -/
@[simp, grind =] theorem isBiperiodic_iff {P Q : ℕ} {S : Set (ℕ × ℕ)} :
    IsBiperiodic P Q S ↔
      0 < P ∧ 0 < Q ∧ ∀ x z, ((x + P, z) ∈ S ↔ (x, z) ∈ S) ∧ ((x, z + Q) ∈ S ↔ (x, z) ∈ S) :=
  Iff.rfl

/-- Shifting the first coordinate by `k * P` preserves membership in a `(P, Q)`-biperiodic set. -/
theorem IsBiperiodic.add_mul_left {P Q : ℕ} {S : Set (ℕ × ℕ)} (hS : IsBiperiodic P Q S)
    (k x z : ℕ) : (x + k * P, z) ∈ S ↔ (x, z) ∈ S := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, (hS.2.2 _ _).1, ih]

/-- Shifting the second coordinate by `k * Q` preserves membership in a `(P, Q)`-biperiodic set. -/
theorem IsBiperiodic.add_mul_right {P Q : ℕ} {S : Set (ℕ × ℕ)} (hS : IsBiperiodic P Q S)
    (k x z : ℕ) : (x, z + k * Q) ∈ S ↔ (x, z) ∈ S := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, (hS.2.2 _ _).2, ih]

/-- Membership in a `(P, Q)`-biperiodic set depends only on `(x % P, z % Q)`. -/
theorem IsBiperiodic.mod_eq {P Q : ℕ} {S : Set (ℕ × ℕ)} (hS : IsBiperiodic P Q S)
    (x z : ℕ) : (x % P, z % Q) ∈ S ↔ (x, z) ∈ S := by
  have hx : x % P + (x / P) * P = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x P
  have hz : z % Q + (z / Q) * Q = z := by rw [Nat.mul_comm]; exact Nat.mod_add_div z Q
  rw [← (hS.add_mul_left (x / P) (x % P) (z % Q)), hx, ← (hS.add_mul_right (z / Q) x (z % Q)), hz]

/-- A function `f : ℕ → ℕ → α` is *biperiodic* with biperiod `(P, Q)` when `0 < P`, `0 < Q`, and
`f` is invariant under shifting either argument by `P` or `Q`. -/
def IsBiperiodicFun {α : Type*} (P Q : ℕ) (f : ℕ → ℕ → α) : Prop :=
  0 < P ∧ 0 < Q ∧ ∀ x z, f (x + P) z = f x z ∧ f x (z + Q) = f x z

/-- Definitional expansion of `IsBiperiodicFun`. -/
theorem isBiperiodicFun_def {α : Type*} (P Q : ℕ) (f : ℕ → ℕ → α) :
    IsBiperiodicFun P Q f =
      (0 < P ∧ 0 < Q ∧ ∀ x z, f (x + P) z = f x z ∧ f x (z + Q) = f x z) := rfl

/-- Logical equivalence characterizing `IsBiperiodicFun`. -/
@[simp, grind =] theorem isBiperiodicFun_iff {α : Type*} {P Q : ℕ} {f : ℕ → ℕ → α} :
    IsBiperiodicFun P Q f ↔
      0 < P ∧ 0 < Q ∧ ∀ x z, f (x + P) z = f x z ∧ f x (z + Q) = f x z := Iff.rfl

/-- Shifting the first argument by `k * P` preserves values of a `(P, Q)`-biperiodic function. -/
theorem IsBiperiodicFun.add_mul_left {α : Type*} {P Q : ℕ} {f : ℕ → ℕ → α}
    (hf : IsBiperiodicFun P Q f) (k x z : ℕ) : f (x + k * P) z = f x z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, (hf.2.2 _ _).1, ih]

/-- Shifting the second argument by `k * Q` preserves values of a `(P, Q)`-biperiodic function. -/
theorem IsBiperiodicFun.add_mul_right {α : Type*} {P Q : ℕ} {f : ℕ → ℕ → α}
    (hf : IsBiperiodicFun P Q f) (k x z : ℕ) : f x (z + k * Q) = f x z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, (hf.2.2 _ _).2, ih]

/-- A `(P, Q)`-biperiodic function satisfies `f (x % P) (z % Q) = f x z`. -/
theorem IsBiperiodicFun.mod_eq {α : Type*} {P Q : ℕ} {f : ℕ → ℕ → α}
    (hf : IsBiperiodicFun P Q f) (x z : ℕ) : f (x % P) (z % Q) = f x z := by
  have hx : x % P + (x / P) * P = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x P
  have hz : z % Q + (z / Q) * Q = z := by rw [Nat.mul_comm]; exact Nat.mod_add_div z Q
  rw [← (hf.add_mul_left (x / P) (x % P) (z % Q)), hx, ← (hf.add_mul_right (z / Q) x (z % Q)), hz]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `culam 1 2 1 = 1` and `cavemanMul 2 (cavemanAdd 1 1) = 2`. -/
theorem exists_caveman_and_culam_one :
    cavemanMul 2 (cavemanAdd 1 1) = 2 ∧ culam 1 2 1 = 1 :=
  ⟨by decide, by rw [culam_one_eq_if]; decide⟩

/-- Non-tautology witness: the constant zero function is not `(0, 1)`-biperiodic since `0 < P` is
required. -/
theorem not_isBiperiodicFun_zero : ¬ IsBiperiodicFun 0 1 (fun _ _ : ℕ ↦ (0 : ℕ)) := by
  rw [isBiperiodicFun_iff]; omega

end Papers.arxiv_2211_14229
