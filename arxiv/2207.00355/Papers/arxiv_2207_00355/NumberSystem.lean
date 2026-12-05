module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positional Number Systems in Commutative Rings and Negative-Base Integers

Positional radix evaluation, complete residue systems, and number systems in commutative rings
(including rings with zero divisors such as hyperbolic and dual integers), together with canonical
natural-number digit sets and the complete characterization of negative-base integer number systems.

Given a base `q` in a commutative ring `R` and a digit set `D : Set R`, `(q, D)` forms a number
system (`Papers.arxiv_2207_00355.IsNumberSystem q D`) when `D` is a complete residue system
modulo `q` (`Papers.arxiv_2207_00355.IsCompleteResidueSystem q D`) and every element `α : R`
admits a finite positional representation `α = ∑ i, r_i * q ^ i` with digits `r_i ∈ D`
(`Papers.arxiv_2207_00355.evalDigits q d = α`). Whenever `q` is a regular element (`IsRegular q`),
positional representations of equal length (or without trailing zeros when `0 ∈ D`) are unique.
Specializing to `ℤ` with canonical digit set
`Papers.arxiv_2207_00355.negBaseDigits b = {0, 1, ..., |b| - 1}`,
`(b, Papers.arxiv_2207_00355.negBaseDigits b)` is a complete residue system if and only if
`b ≠ 0`, and a number system for `ℤ` if and only if `b ≤ -2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355`:

- **Horner / positional digit evaluation**:
  `Papers.arxiv_2207_00355.evalDigits`, `Papers.arxiv_2207_00355.evalDigits_def`,
  `Papers.arxiv_2207_00355.evalDigits_nil`, `Papers.arxiv_2207_00355.evalDigits_cons`,
  `Papers.arxiv_2207_00355.evalDigits_singleton`, `Papers.arxiv_2207_00355.evalDigits_append`,
  `Papers.arxiv_2207_00355.evalDigits_replicate_zero`,
  `Papers.arxiv_2207_00355.evalDigits_eq_sum_fin`, `Papers.arxiv_2207_00355.map_evalDigits`,
  `Papers.arxiv_2207_00355.dvd_evalDigits_sub_head`.
- **Complete residue systems and ring number systems**:
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem`,
  `Papers.arxiv_2207_00355.isCompleteResidueSystem_def`,
  `Papers.arxiv_2207_00355.isCompleteResidueSystem_iff`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.exists_mem_and_dvd_sub`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.eq_of_dvd_sub`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.nonempty`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.map_ringEquiv`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.evalDigits_eq_of_length_eq`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.evalDigits_unique_of_getLast_ne_zero`,
  `Papers.arxiv_2207_00355.IsNumberSystem`, `Papers.arxiv_2207_00355.isNumberSystem_def`,
  `Papers.arxiv_2207_00355.isNumberSystem_iff`,
  `Papers.arxiv_2207_00355.isNumberSystem_iff_exists_sum_fin`,
  `Papers.arxiv_2207_00355.IsNumberSystem.isCompleteResidueSystem`,
  `Papers.arxiv_2207_00355.IsNumberSystem.exists_evalDigits`,
  `Papers.arxiv_2207_00355.IsNumberSystem.exists_sum_fin`,
  `Papers.arxiv_2207_00355.IsNumberSystem.existsUnique_evalDigits`,
  `Papers.arxiv_2207_00355.IsNumberSystem.map_ringEquiv`,
  `Papers.arxiv_2207_00355.not_isNumberSystem_empty`,
  `Papers.arxiv_2207_00355.not_isNumberSystem_singleton_zero`.
- **Canonical natural-number digit sets**:
  `Papers.arxiv_2207_00355.natDigitSet`, `Papers.arxiv_2207_00355.natDigitSet_def`,
  `Papers.arxiv_2207_00355.mem_natDigitSet_iff`, `Papers.arxiv_2207_00355.natDigitSet_zero`,
  `Papers.arxiv_2207_00355.natDigitSet_one`,
  `Papers.arxiv_2207_00355.zero_mem_natDigitSet_iff`,
  `Papers.arxiv_2207_00355.finite_natDigitSet`, `Papers.arxiv_2207_00355.ncard_natDigitSet`,
  `Papers.arxiv_2207_00355.image_ringHom_natDigitSet`.
- **Negative-base integer number systems**:
  `Papers.arxiv_2207_00355.negBaseDigits`, `Papers.arxiv_2207_00355.negBaseDigits_def`,
  `Papers.arxiv_2207_00355.mem_negBaseDigits_iff`,
  `Papers.arxiv_2207_00355.isCompleteResidueSystem_negBaseDigits_iff`,
  `Papers.arxiv_2207_00355.isNumberSystem_negBaseDigits_iff`,
  `Papers.arxiv_2207_00355.existsUnique_evalDigits_negBaseDigits`,
  `Papers.arxiv_2207_00355.isNumberSystem_negBaseDigits_neg_two`,
  `Papers.arxiv_2207_00355.not_isNumberSystem_negBaseDigits_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.00355v1`), Section 1
(lines 74–97):
- Negative-base integer radix representations `n = a_0 + ⋯ + a_l b^l` for `b ≤ -2` (lines 75–78):
  `Papers.arxiv_2207_00355.negBaseDigits`,
  `Papers.arxiv_2207_00355.isCompleteResidueSystem_negBaseDigits_iff`,
  `Papers.arxiv_2207_00355.isNumberSystem_negBaseDigits_iff`,
  `Papers.arxiv_2207_00355.existsUnique_evalDigits_negBaseDigits`.
- Complete residue systems, ring number systems `(γ, 𝔑)`, canonical natural-number digit sets
  `{0, 1, ..., N - 1}`, and uniqueness of positional representations (lines 79–90):
  `Papers.arxiv_2207_00355.evalDigits`, `Papers.arxiv_2207_00355.IsCompleteResidueSystem`,
  `Papers.arxiv_2207_00355.IsNumberSystem`,
  `Papers.arxiv_2207_00355.isNumberSystem_iff_exists_sum_fin`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.evalDigits_eq_of_length_eq`,
  `Papers.arxiv_2207_00355.IsCompleteResidueSystem.evalDigits_unique_of_getLast_ne_zero`,
  `Papers.arxiv_2207_00355.natDigitSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355

/-! ### Horner / Positional Digit Evaluation -/

section EvalDigitsSemiring

variable {R : Type*} [Semiring R]

/-- Evaluate a list of digits `d = [r₀, r₁, ..., rₖ]` at base `q` in Horner form
`r₀ + q * (r₁ + q * ⋯)`. -/
def evalDigits (q : R) (d : List R) : R :=
  d.foldr (fun r acc ↦ r + q * acc) 0

/-- Unfolding equation for `evalDigits` in terms of `List.foldr`. -/
theorem evalDigits_def (q : R) (d : List R) :
    evalDigits q d = d.foldr (fun r acc ↦ r + q * acc) 0 := rfl

@[simp, grind =]
theorem evalDigits_nil (q : R) : evalDigits q ([] : List R) = 0 := rfl

@[simp, grind =]
theorem evalDigits_cons (q r : R) (d : List R) :
    evalDigits q (r :: d) = r + q * evalDigits q d := rfl

/-- Evaluating a single-digit list `[r]` at any base `q` yields `r`. -/
theorem evalDigits_singleton (q r : R) : evalDigits q [r] = r := by
  simp

/-- Positional evaluation of an appended digit list splits at `q ^ d₁.length`. -/
theorem evalDigits_append (q : R) (d₁ d₂ : List R) :
    evalDigits q (d₁ ++ d₂) = evalDigits q d₁ + q ^ d₁.length * evalDigits q d₂ := by
  induction d₁ with
  | nil => simp
  | cons r tl ih =>
    simp only [List.cons_append, evalDigits_cons, ih, List.length_cons, mul_add]
    rw [← add_assoc, ← mul_assoc, ← pow_succ']

/-- Evaluating a list of `k` zero digits at base `q` yields `0`. -/
@[simp, grind =]
theorem evalDigits_replicate_zero (q : R) (k : ℕ) :
    evalDigits q (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma evalDigits_eq_zero_of_forall_eq_zero (q : R) {d : List R}
    (hd : ∀ r ∈ d, r = 0) : evalDigits q d = 0 := by
  induction d with
  | nil => simp
  | cons r tl ih =>
    rw [evalDigits_cons, hd r List.mem_cons_self, ih (fun x hx ↦ hd x (List.mem_cons_of_mem r hx)),
      mul_zero, add_zero]

/-- Ring homomorphisms commute with positional digit evaluation `evalDigits`. -/
theorem map_evalDigits {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (q : R) (d : List R) :
    f (evalDigits q d) = evalDigits (f q) (d.map f) := by
  induction d with
  | nil => simp
  | cons r tl ih => simp [ih]

end EvalDigitsSemiring

section EvalDigitsCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, Horner evaluation `evalDigits q d` equals the positional power
sum `∑ i : Fin d.length, d[i] * q ^ (i : ℕ)`. -/
theorem evalDigits_eq_sum_fin (q : R) (d : List R) :
    evalDigits q d = ∑ i : Fin d.length, d[i] * q ^ (i : ℕ) := by
  induction d with
  | nil => simp
  | cons r tl ih =>
    change evalDigits q (r :: tl) = ∑ i : Fin (tl.length + 1), (r :: tl)[i] * q ^ (i : ℕ)
    rw [evalDigits_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum]
    refine congrArg (r + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring

end EvalDigitsCommSemiring

section EvalDigitsCommRing

variable {R : Type*} [CommRing R]

/-- For a nonempty digit list `d = r :: tl`, the base `q` divides `evalDigits q d - r`. -/
theorem dvd_evalDigits_sub_head (q : R) {r : R} {d tl : List R} (hd : d = r :: tl) :
    q ∣ evalDigits q d - r := by
  subst hd
  exact ⟨evalDigits q tl, by simp⟩

end EvalDigitsCommRing

/-! ### Complete Residue Systems and Number Systems in Commutative Rings -/

section ResidueAndNumberSystem

variable {R : Type*} [CommRing R]

/-- A subset `D : Set R` is a complete residue system modulo `q` if every `α : R` is congruent
modulo `q` to a unique element `r ∈ D`. -/
def IsCompleteResidueSystem (q : R) (D : Set R) : Prop :=
  ∀ α : R, ∃! r : R, r ∈ D ∧ q ∣ α - r

/-- Definitional equation for `IsCompleteResidueSystem`. -/
theorem isCompleteResidueSystem_def (q : R) (D : Set R) :
    IsCompleteResidueSystem q D = (∀ α : R, ∃! r : R, r ∈ D ∧ q ∣ α - r) := rfl

@[simp, grind =]
theorem isCompleteResidueSystem_iff (q : R) (D : Set R) :
    IsCompleteResidueSystem q D ↔ ∀ α : R, ∃! r : R, r ∈ D ∧ q ∣ α - r := Iff.rfl

/-- Every ring element `α` admits a residue representative `r ∈ D` with `q ∣ α - r`. -/
theorem IsCompleteResidueSystem.exists_mem_and_dvd_sub {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) (α : R) :
    ∃ r ∈ D, q ∣ α - r := by
  obtain ⟨r, ⟨hr, hdvd⟩, _⟩ := hD α
  exact ⟨r, hr, hdvd⟩

/-- Distinct elements of a complete residue system modulo `q` are incongruent modulo `q`. -/
theorem IsCompleteResidueSystem.eq_of_dvd_sub {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) {r s : R} (hr : r ∈ D) (hs : s ∈ D) (hdvd : q ∣ r - s) :
    r = s :=
  ((hD r).unique ⟨hr, by simp⟩ ⟨hs, hdvd⟩)

/-- Every complete residue system in a commutative ring is nonempty. -/
theorem IsCompleteResidueSystem.nonempty {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) : D.Nonempty := by
  obtain ⟨r, hr, _⟩ := hD.exists_mem_and_dvd_sub 0
  exact ⟨r, hr⟩

private lemma IsCompleteResidueSystem.image_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S)
    {q : R} {D : Set R} (hD : IsCompleteResidueSystem q D) :
    IsCompleteResidueSystem (e q) (e '' D) := by
  intro β
  obtain ⟨r, ⟨hrD, hdvd⟩, huniq⟩ := hD (e.symm β)
  refine ⟨e r, ⟨⟨r, hrD, rfl⟩, ?_⟩, ?_⟩
  · have hsub : β - e r = e (e.symm β - r) := by simp
    rw [hsub]
    exact map_dvd e hdvd
  · rintro _ ⟨⟨s, hsD, rfl⟩, hdvd'⟩
    apply congrArg e
    refine huniq s ⟨hsD, ?_⟩
    have hsub : e.symm β - s = e.symm (β - e s) := by simp
    rw [hsub]
    simpa using map_dvd e.symm hdvd'

/-- Complete residue systems are preserved and reflected along ring equivalences. -/
theorem IsCompleteResidueSystem.map_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S)
    {q : R} {D : Set R} :
    IsCompleteResidueSystem (e q) (e '' D) ↔ IsCompleteResidueSystem q D := by
  refine ⟨fun h ↦ ?_, fun hD ↦ hD.image_ringEquiv e⟩
  have h' := h.image_ringEquiv e.symm
  rwa [e.symm_apply_apply, Set.image_image,
    show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply, Set.image_id] at h'

/-- If `D` is a complete residue system modulo a regular element `q`, two digit lists in `D` of the
same length with equal evaluations at base `q` are equal. -/
theorem IsCompleteResidueSystem.evalDigits_eq_of_length_eq {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) (hq : IsRegular q) {d₁ d₂ : List R}
    (hlen : d₁.length = d₂.length) (hd₁ : ∀ r ∈ d₁, r ∈ D) (hd₂ : ∀ r ∈ d₂, r ∈ D)
    (heval : evalDigits q d₁ = evalDigits q d₂) :
    d₁ = d₂ := by
  induction d₁ generalizing d₂ with
  | nil =>
    cases d₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons r₁ tl₁ ih =>
    cases d₂ with
    | nil => simp at hlen
    | cons r₂ tl₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [evalDigits_cons] at heval
      have hdvd : q ∣ r₁ - r₂ :=
        ⟨evalDigits q tl₂ - evalDigits q tl₁,
          calc r₁ - r₂ = (r₂ + q * evalDigits q tl₂) - q * evalDigits q tl₁ - r₂ := by
                rw [← heval, add_sub_cancel_right]
            _ = q * (evalDigits q tl₂ - evalDigits q tl₁) := by ring⟩
      have hr_eq : r₁ = r₂ :=
        hD.eq_of_dvd_sub (hd₁ r₁ List.mem_cons_self) (hd₂ r₂ List.mem_cons_self) hdvd
      subst hr_eq
      have hmul : q * evalDigits q tl₁ = q * evalDigits q tl₂ := add_left_cancel heval
      have htl_eval : evalDigits q tl₁ = evalDigits q tl₂ := hq.left hmul
      rw [ih hlen (fun x hx ↦ hd₁ x (List.mem_cons_of_mem r₁ hx))
        (fun x hx ↦ hd₂ x (List.mem_cons_of_mem r₁ hx)) htl_eval]

private lemma eq_of_evalDigits_eq_of_length_le {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) (hq : IsRegular q) (h0 : (0 : R) ∈ D)
    {d₁ d₂ : List R} (hlen : d₁.length ≤ d₂.length)
    (hd₁ : ∀ r ∈ d₁, r ∈ D) (hd₂ : ∀ r ∈ d₂, r ∈ D)
    (hlast₂ : ∀ h : d₂ ≠ [], d₂.getLast h ≠ 0)
    (heval : evalDigits q d₁ = evalDigits q d₂) :
    d₁ = d₂ := by
  set k := d₂.length - d₁.length
  let d₁' := d₁ ++ List.replicate k 0
  have hlen' : d₁'.length = d₂.length := by
    simp only [d₁', List.length_append, List.length_replicate]
    omega
  have hd₁' : ∀ r ∈ d₁', r ∈ D := by
    intro r hr
    rcases List.mem_append.mp hr with hr₁ | hr₀
    · exact hd₁ r hr₁
    · rw [List.eq_of_mem_replicate hr₀]
      exact h0
  have heval' : evalDigits q d₁' = evalDigits q d₂ := by
    simp [d₁', evalDigits_append, heval]
  have heq : d₁' = d₂ := hD.evalDigits_eq_of_length_eq hq hlen' hd₁' hd₂ heval'
  cases hk : k with
  | zero =>
    simpa [d₁', hk] using heq
  | succ m =>
    exfalso
    have hpad : (d₁ ++ List.replicate m (0 : R)) ++ [0] = d₂ := by
      simpa [d₁', hk, List.replicate_succ', List.append_assoc] using heq
    subst hpad
    have hd₂_ne : (d₁ ++ List.replicate m (0 : R)) ++ [0] ≠ [] := by simp
    exact hlast₂ hd₂_ne (by simp)

/-- If `D` is a complete residue system modulo a regular element `q` with `0 ∈ D`, positional
representations in `D` with no trailing zero digit are unique. -/
theorem IsCompleteResidueSystem.evalDigits_unique_of_getLast_ne_zero {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) (hq : IsRegular q) (h0 : (0 : R) ∈ D)
    {d₁ d₂ : List R} (hd₁ : ∀ r ∈ d₁, r ∈ D) (hd₂ : ∀ r ∈ d₂, r ∈ D)
    (hlast₁ : ∀ h : d₁ ≠ [], d₁.getLast h ≠ 0) (hlast₂ : ∀ h : d₂ ≠ [], d₂.getLast h ≠ 0)
    (heval : evalDigits q d₁ = evalDigits q d₂) :
    d₁ = d₂ := by
  rcases le_total d₁.length d₂.length with hle | hge
  · exact eq_of_evalDigits_eq_of_length_le hD hq h0 hle hd₁ hd₂ hlast₂ heval
  · exact (eq_of_evalDigits_eq_of_length_le hD hq h0 hge hd₂ hd₁ hlast₁ heval.symm).symm

/-- A pair `(q, D)` is a number system for a commutative ring `R` if `D` is a complete residue
system modulo `q` and every element `α : R` is the evaluation at base `q` of a list of digits
from `D`. -/
def IsNumberSystem (q : R) (D : Set R) : Prop :=
  IsCompleteResidueSystem q D ∧ ∀ α : R, ∃ d : List R, (∀ r ∈ d, r ∈ D) ∧ evalDigits q d = α

/-- Definitional equation for `IsNumberSystem`. -/
theorem isNumberSystem_def (q : R) (D : Set R) :
    IsNumberSystem q D =
      (IsCompleteResidueSystem q D ∧
        ∀ α : R, ∃ d : List R, (∀ r ∈ d, r ∈ D) ∧ evalDigits q d = α) := rfl

@[simp, grind =]
theorem isNumberSystem_iff (q : R) (D : Set R) :
    IsNumberSystem q D ↔
      IsCompleteResidueSystem q D ∧
        ∀ α : R, ∃ d : List R, (∀ r ∈ d, r ∈ D) ∧ evalDigits q d = α := Iff.rfl

/-- The digit set of a number system `(q, D)` is a complete residue system modulo `q`. -/
theorem IsNumberSystem.isCompleteResidueSystem {q : R} {D : Set R} (h : IsNumberSystem q D) :
    IsCompleteResidueSystem q D := h.1

/-- Every ring element `α` has a digit representation in `D` evaluating to `α` at base `q`. -/
theorem IsNumberSystem.exists_evalDigits {q : R} {D : Set R} (h : IsNumberSystem q D) (α : R) :
    ∃ d : List R, (∀ r ∈ d, r ∈ D) ∧ evalDigits q d = α := h.2 α

/-- In a number system `(q, D)`, every element `α : R` can be written as a nonempty finite power
sum `∑ i : Fin (k + 1), r i * q ^ (i : ℕ)` with digits `r i ∈ D`. -/
theorem IsNumberSystem.exists_sum_fin {q : R} {D : Set R} (h : IsNumberSystem q D) (α : R) :
    ∃ (k : ℕ) (r : Fin (k + 1) → R),
      (∀ i, r i ∈ D) ∧ α = ∑ i : Fin (k + 1), r i * q ^ (i : ℕ) := by
  obtain ⟨r₀, hr₀, β, hβ⟩ := h.isCompleteResidueSystem.exists_mem_and_dvd_sub α
  obtain ⟨tl, htlD, htl_eval⟩ := h.exists_evalDigits β
  let d : List R := r₀ :: tl
  refine ⟨tl.length, fun i ↦ d[i], fun i ↦ ?_, ?_⟩
  · dsimp only
    have hmem : d[i] ∈ r₀ :: tl := List.getElem_mem i.isLt
    rcases List.mem_cons.mp hmem with hhead | htail
    · rw [hhead]
      exact hr₀
    · exact htlD _ htail
  · have hd_eval : evalDigits q d = α := by
      rw [evalDigits_cons, htl_eval]
      calc r₀ + q * β = r₀ + (α - r₀) := by rw [← hβ]
        _ = α := by ring
    rw [← hd_eval, evalDigits_eq_sum_fin]
    rfl

/-- A pair `(q, D)` is a number system if and only if `D` is a complete residue system modulo `q`
and every `α : R` admits a nonempty finite power sum representation
`α = ∑ i : Fin (k + 1), r i * q ^ (i : ℕ)` with digits `r i ∈ D`. -/
theorem isNumberSystem_iff_exists_sum_fin {q : R} {D : Set R} :
    IsNumberSystem q D ↔
      IsCompleteResidueSystem q D ∧
        ∀ α : R, ∃ (k : ℕ) (r : Fin (k + 1) → R),
          (∀ i, r i ∈ D) ∧ α = ∑ i : Fin (k + 1), r i * q ^ (i : ℕ) := by
  refine ⟨fun h ↦ ⟨h.isCompleteResidueSystem, fun α ↦ h.exists_sum_fin α⟩, ?_⟩
  rintro ⟨hD, hsum⟩
  refine ⟨hD, fun α ↦ ?_⟩
  obtain ⟨k, r, hrD, hα⟩ := hsum α
  refine ⟨List.ofFn r, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hrD i
  · rw [evalDigits_eq_sum_fin, hα]
    refine Finset.sum_equiv (finCongr List.length_ofFn) (fun _ ↦ by simp) (fun i _ ↦ ?_)
    simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]
    rfl

private lemma exists_trimmed_evalDigits (q : R) {D : Set R} :
    ∀ n : ℕ, ∀ d : List R, d.length ≤ n → (∀ r ∈ d, r ∈ D) →
      ∃ d' : List R, (∀ r ∈ d', r ∈ D) ∧ (∀ h : d' ≠ [], d'.getLast h ≠ 0) ∧
        evalDigits q d' = evalDigits q d
  | 0, d, hlen, _ => by
    have hd : d = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hd
    exact ⟨[], by simp, fun h ↦ (h rfl).elim, rfl⟩
  | n + 1, d, hlen, hdD => by
    classical
    by_cases hne : d = []
    · subst hne
      exact ⟨[], by simp, fun h ↦ (h rfl).elim, rfl⟩
    · by_cases hlast : d.getLast hne = 0
      · have hsplit : d.dropLast ++ [0] = d := by
          rw [← hlast]
          exact List.dropLast_append_getLast hne
        have hlen' : d.dropLast.length ≤ n := by
          have hdl : d.dropLast.length + 1 = d.length := by
            simpa using congrArg List.length hsplit
          omega
        have hdD' : ∀ r ∈ d.dropLast, r ∈ D :=
          fun r hr ↦ hdD r (List.dropLast_subset d hr)
        obtain ⟨d', hd'D, hd'last, hd'eval⟩ := exists_trimmed_evalDigits q n d.dropLast hlen' hdD'
        refine ⟨d', hd'D, hd'last, ?_⟩
        calc evalDigits q d' = evalDigits q d.dropLast := hd'eval
          _ = evalDigits q (d.dropLast ++ [0]) := by
              rw [evalDigits_append, evalDigits_singleton, mul_zero, add_zero]
          _ = evalDigits q d := congrArg (evalDigits q) hsplit
      · exact ⟨d, hdD, fun _ ↦ hlast, rfl⟩

/-- In a number system `(q, D)` with regular base `q` and `0 ∈ D`, every ring element `α` admits a
unique trailing-zero-free digit list `d` in `D` with `evalDigits q d = α`. -/
theorem IsNumberSystem.existsUnique_evalDigits {q : R} {D : Set R} (h : IsNumberSystem q D)
    (hq : IsRegular q) (h0 : (0 : R) ∈ D) (α : R) :
    ∃! d : List R, (∀ r ∈ d, r ∈ D) ∧ (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧ evalDigits q d = α := by
  obtain ⟨d₀, hd₀D, hd₀eval⟩ := h.exists_evalDigits α
  obtain ⟨d, hdD, hdlast, hdeval⟩ := exists_trimmed_evalDigits q d₀.length d₀ le_rfl hd₀D
  refine ⟨d, ⟨hdD, hdlast, hdeval.trans hd₀eval⟩, ?_⟩
  rintro d' ⟨hd'D, hd'last, hd'eval⟩
  exact h.isCompleteResidueSystem.evalDigits_unique_of_getLast_ne_zero hq h0
    hd'D hdD hd'last hdlast (hd'eval.trans (hdeval.trans hd₀eval).symm)

private lemma IsNumberSystem.image_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S)
    {q : R} {D : Set R} (h : IsNumberSystem q D) :
    IsNumberSystem (e q) (e '' D) := by
  refine ⟨(IsCompleteResidueSystem.map_ringEquiv e).mpr h.isCompleteResidueSystem, fun β ↦ ?_⟩
  obtain ⟨d, hdD, heval⟩ := h.exists_evalDigits (e.symm β)
  refine ⟨d.map e, ?_, ?_⟩
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact ⟨r, hdD r hr, rfl⟩
  · rw [← map_evalDigits e q d, heval, e.apply_symm_apply]

/-- Number systems are preserved and reflected along ring equivalences. -/
theorem IsNumberSystem.map_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S)
    {q : R} {D : Set R} :
    IsNumberSystem (e q) (e '' D) ↔ IsNumberSystem q D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_ringEquiv e⟩
  have h' := h.image_ringEquiv e.symm
  rwa [e.symm_apply_apply, Set.image_image,
    show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply, Set.image_id] at h'

/-- The empty set is never a number system in a commutative ring. -/
theorem not_isNumberSystem_empty (q : R) : ¬ IsNumberSystem q (∅ : Set R) :=
  fun h ↦ Set.not_nonempty_empty h.isCompleteResidueSystem.nonempty

/-- In a nontrivial commutative ring, `{0}` is never a number system for any base `q`. -/
theorem not_isNumberSystem_singleton_zero [Nontrivial R] (q : R) :
    ¬ IsNumberSystem q ({0} : Set R) := by
  intro h
  obtain ⟨d, hd, heval⟩ := h.exists_evalDigits 1
  have hzero : evalDigits q d = 0 :=
    evalDigits_eq_zero_of_forall_eq_zero q fun r hr ↦ Set.mem_singleton_iff.mp (hd r hr)
  exact zero_ne_one (hzero.symm.trans heval)

end ResidueAndNumberSystem

/-! ### Canonical Natural-Number Digit Sets -/

section NatDigitSet

/-- The canonical natural-number digit set `{0, 1, ..., N - 1}` in a semiring `R`, defined as the
image of `{k : ℕ | k < N}` under `Nat.cast` (empty when `N = 0`). -/
def natDigitSet (R : Type*) [Semiring R] (N : ℕ) : Set R :=
  {r : R | ∃ k : ℕ, k < N ∧ (k : R) = r}

/-- Definitional equation for `natDigitSet`. -/
theorem natDigitSet_def (R : Type*) [Semiring R] (N : ℕ) :
    natDigitSet R N = {r : R | ∃ k : ℕ, k < N ∧ (k : R) = r} := rfl

@[simp, grind =]
theorem mem_natDigitSet_iff {R : Type*} [Semiring R] {N : ℕ} {r : R} :
    r ∈ natDigitSet R N ↔ ∃ k : ℕ, k < N ∧ (k : R) = r := Iff.rfl

private lemma natDigitSet_eq_image_Iio (R : Type*) [Semiring R] (N : ℕ) :
    natDigitSet R N = ((↑) : ℕ → R) '' Set.Iio N := rfl

@[simp]
theorem natDigitSet_zero (R : Type*) [Semiring R] : natDigitSet R 0 = ∅ := by
  ext r
  simp

/-- The natural-number digit set of size `1` in any semiring is `{0}`. -/
theorem natDigitSet_one (R : Type*) [Semiring R] : natDigitSet R 1 = {0} := by
  ext r
  simp [eq_comm]

/-- Zero belongs to `natDigitSet R N` in any semiring if and only if `0 < N`. -/
theorem zero_mem_natDigitSet_iff {R : Type*} [Semiring R] {N : ℕ} :
    (0 : R) ∈ natDigitSet R N ↔ 0 < N :=
  ⟨fun ⟨_, hk, _⟩ ↦ Nat.zero_lt_of_lt hk, fun hN ↦ ⟨0, hN, Nat.cast_zero⟩⟩

/-- Every canonical natural-number digit set `natDigitSet R N` is finite. -/
theorem finite_natDigitSet (R : Type*) [Semiring R] (N : ℕ) : (natDigitSet R N).Finite := by
  rw [natDigitSet_eq_image_Iio]
  exact (Set.finite_Iio N).image _

/-- In a characteristic-zero semiring, `natDigitSet R N` has cardinality `N`. -/
theorem ncard_natDigitSet (R : Type*) [Semiring R] [CharZero R] (N : ℕ) :
    (natDigitSet R N).ncard = N := by
  rw [natDigitSet_eq_image_Iio, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_Iio]
  simp

/-- Ring homomorphisms map `natDigitSet R N` onto `natDigitSet S N`. -/
theorem image_ringHom_natDigitSet {R S F : Type*} [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (N : ℕ) :
    f '' natDigitSet R N = natDigitSet S N := by
  ext s
  simp only [Set.mem_image, mem_natDigitSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (map_natCast f k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(k : R), ⟨k, hk, rfl⟩, map_natCast f k⟩

end NatDigitSet

/-! ### Negative-Base Integer Number Systems -/

section NegBaseIntegers

/-- The canonical digit set `{0, 1, ..., |b| - 1}` in `ℤ` associated with an integer base `b`
(empty when `b = 0`). -/
def negBaseDigits (b : ℤ) : Set ℤ :=
  natDigitSet ℤ b.natAbs

/-- Definitional equation for `negBaseDigits`. -/
theorem negBaseDigits_def (b : ℤ) : negBaseDigits b = natDigitSet ℤ b.natAbs := rfl

@[simp, grind =]
theorem mem_negBaseDigits_iff {b r : ℤ} :
    r ∈ negBaseDigits b ↔ 0 ≤ r ∧ r < |b| := by
  rw [negBaseDigits_def, mem_natDigitSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.cast_nonneg k, ?_⟩
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_lt.mpr hk
  · rintro ⟨hr0, hrb⟩
    refine ⟨r.toNat, ?_, Int.toNat_of_nonneg hr0⟩
    have hlt : (r.toNat : ℤ) < (b.natAbs : ℤ) := by
      rwa [Int.toNat_of_nonneg hr0, Int.natCast_natAbs]
    exact Int.ofNat_lt.mp hlt

/-- The canonical digit set `negBaseDigits b` is a complete residue system modulo `b` in `ℤ`
if and only if `b ≠ 0`. -/
theorem isCompleteResidueSystem_negBaseDigits_iff (b : ℤ) :
    IsCompleteResidueSystem b (negBaseDigits b) ↔ b ≠ 0 := by
  refine ⟨fun h hb ↦ ?_, fun hb α ↦ ?_⟩
  · subst hb
    obtain ⟨r, hr⟩ := h.nonempty
    rw [mem_negBaseDigits_iff, abs_zero] at hr
    omega
  · refine ⟨α % b, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_negBaseDigits_iff]
      exact ⟨Int.emod_nonneg α hb, Int.emod_lt_abs α hb⟩
    · exact ⟨α / b, by linarith [Int.mul_ediv_add_emod α b]⟩
    · rintro s ⟨hs, k, hk⟩
      rw [mem_negBaseDigits_iff] at hs
      have hr0 : 0 ≤ α % b := Int.emod_nonneg α hb
      have hrb : α % b < |b| := Int.emod_lt_abs α hb
      have hdiff : s - α % b = b * (α / b - k) := by
        rw [mul_sub]
        linarith [Int.mul_ediv_add_emod α b]
      have hm0 : α / b - k = 0 := by
        by_contra hm
        rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
          rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
        · rw [abs_of_neg hb_neg] at hs hrb; nlinarith
        · rw [abs_of_neg hb_neg] at hs hrb; nlinarith
        · rw [abs_of_pos hb_pos] at hs hrb; nlinarith
        · rw [abs_of_pos hb_pos] at hs hrb; nlinarith
      rw [hm0, mul_zero] at hdiff
      linarith

private lemma evalDigits_nonneg_of_nonneg {b : ℤ} (hb : 0 ≤ b) :
    ∀ {d : List ℤ}, (∀ r ∈ d, 0 ≤ r) → 0 ≤ evalDigits b d
  | [], _ => le_rfl
  | r :: tl, hd => by
    rw [evalDigits_cons]
    exact add_nonneg (hd r List.mem_cons_self)
      (mul_nonneg hb (evalDigits_nonneg_of_nonneg hb fun x hx ↦ hd x (List.mem_cons_of_mem r hx)))

private def negBaseMeasure (n : ℤ) : ℕ :=
  2 * n.natAbs + if n < 0 then 1 else 0

private lemma negBaseMeasure_step_lt {b n : ℤ} (hb : b ≤ -2) (hn : n ≠ 0) :
    negBaseMeasure (-(n / (-b))) < negBaseMeasure n := by
  set B : ℤ := -b
  have hB : 2 ≤ B := by omega
  set r : ℤ := n % B
  set q : ℤ := -(n / B)
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrB : r < B := Int.emod_lt_of_pos n (by omega)
  have hdiv : r - B * q = n := by
    have h := Int.mul_ediv_add_emod n B
    dsimp [r, q]
    linarith
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hBq_pos : 0 < B * q := by linarith
    have hq_pos : 0 < q := by nlinarith
    have hprod_nonneg : 0 ≤ (B - 1) * (q - 1) := mul_nonneg (by omega) (by omega)
    have hq_le : q ≤ -n := by nlinarith
    have hq_not_neg : ¬ q < 0 := by omega
    simp only [negBaseMeasure, hn_neg, hq_not_neg, ↓reduceIte]
    omega
  · have hBq_lt : B * q < B := by linarith
    have hq_le_zero : q ≤ 0 := by nlinarith
    rcases eq_or_lt_of_le hq_le_zero with hq0 | hq_neg
    · have hn_not_neg : ¬ n < 0 := by omega
      rw [hq0]
      simp only [negBaseMeasure, hn_not_neg, lt_irrefl, ↓reduceIte]
      omega
    · have h2q_le : 2 * (-q) ≤ n := by nlinarith
      have hn_not_neg : ¬ n < 0 := by omega
      simp only [negBaseMeasure, hn_not_neg, hq_neg, ↓reduceIte]
      omega

private lemma exists_evalDigits_of_le_neg_two {b : ℤ} (hb : b ≤ -2) :
    ∀ k : ℕ, ∀ n : ℤ, negBaseMeasure n ≤ k →
      ∃ d : List ℤ, (∀ r ∈ d, r ∈ negBaseDigits b) ∧ evalDigits b d = n
  | 0, n, hm => by
    have hn0 : n = 0 := by
      unfold negBaseMeasure at hm
      omega
    subst hn0
    exact ⟨[], by simp, by simp⟩
  | k + 1, n, hm => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨[], by simp, by simp⟩
    · have hlt : negBaseMeasure (-(n / (-b))) < negBaseMeasure n := negBaseMeasure_step_lt hb hn
      have hle : negBaseMeasure (-(n / (-b))) ≤ k := by omega
      obtain ⟨tl, htlD, htl_eval⟩ := exists_evalDigits_of_le_neg_two hb k (-(n / (-b))) hle
      let r : ℤ := n % (-b)
      refine ⟨r :: tl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · rw [mem_negBaseDigits_iff, abs_of_neg (by omega)]
          exact ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n (by omega)⟩
        · exact htlD x hmem
      · rw [evalDigits_cons, htl_eval]
        have h := Int.mul_ediv_add_emod n (-b)
        dsimp [r]
        linarith

/-- The pair `(b, negBaseDigits b)` is a number system for `ℤ` if and only if `b ≤ -2`. -/
theorem isNumberSystem_negBaseDigits_iff (b : ℤ) :
    IsNumberSystem b (negBaseDigits b) ↔ b ≤ -2 := by
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · by_contra hge
    have hge' : -1 ≤ b := by omega
    by_cases hb_neg_one : b = -1
    · subst hb_neg_one
      have hd1 : negBaseDigits (-1) = {0} := by
        rw [negBaseDigits_def]
        exact natDigitSet_one ℤ
      rw [hd1] at h
      exact not_isNumberSystem_singleton_zero (-1 : ℤ) h
    · have hb_nonneg : 0 ≤ b := by omega
      obtain ⟨d, hd, heval⟩ := h.exists_evalDigits (-1)
      have hnonneg : 0 ≤ evalDigits b d :=
        evalDigits_nonneg_of_nonneg hb_nonneg fun r hr ↦ (mem_negBaseDigits_iff.mp (hd r hr)).1
      omega
  · refine ⟨(isCompleteResidueSystem_negBaseDigits_iff b).mpr (by omega), fun n ↦ ?_⟩
    exact exists_evalDigits_of_le_neg_two hb (negBaseMeasure n) n le_rfl

/-- For every negative integer base `b ≤ -2`, every integer `n : ℤ` admits a unique
trailing-zero-free representation in `negBaseDigits b` at base `b`. -/
theorem existsUnique_evalDigits_negBaseDigits {b : ℤ} (hb : b ≤ -2) (n : ℤ) :
    ∃! d : List ℤ,
      (∀ r ∈ d, r ∈ negBaseDigits b) ∧
        (∀ hd : d ≠ [], d.getLast hd ≠ 0) ∧
        evalDigits b d = n := by
  refine ((isNumberSystem_negBaseDigits_iff b).mpr hb).existsUnique_evalDigits
    (IsRegular.of_ne_zero (by omega)) ?_ n
  rw [mem_negBaseDigits_iff]
  exact ⟨le_rfl, abs_pos.mpr (by omega)⟩

/-- Base `-2` with digit set `{0, 1}` forms a number system for `ℤ` (negabinary system). -/
theorem isNumberSystem_negBaseDigits_neg_two :
    IsNumberSystem (-2 : ℤ) (negBaseDigits (-2)) :=
  (isNumberSystem_negBaseDigits_iff (-2)).mpr le_rfl

/-- Positive base `2` with digit set `{0, 1}` is not a number system for all of `ℤ`. -/
theorem not_isNumberSystem_negBaseDigits_two :
    ¬ IsNumberSystem (2 : ℤ) (negBaseDigits 2) := by
  rw [isNumberSystem_negBaseDigits_iff]
  omega

end NegBaseIntegers

end Papers.arxiv_2207_00355
