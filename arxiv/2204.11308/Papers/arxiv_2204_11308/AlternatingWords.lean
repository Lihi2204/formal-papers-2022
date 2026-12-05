module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2204_11308.Defs

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Alternating Free-Product Normal Forms and Syllable Lengths

This module develops alternating free-product normal forms and syllable-length APIs for free
groups, formalized in Lean with standard axioms.

Specifically, it provides:
1. Run counting `countBoolRuns` and the $(y, \{z_i\})$-syllabic length `yzSyllableLength` on
   $\mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$.
2. A general alternating normal form `altProd ι a₀ m₀ s` for the free product
   $\mathrm{FreeGroup}(\beta) * \langle a_0 \rangle$ inside $\mathrm{FreeGroup}(\alpha)$,
   together with uniqueness (`altProd_eq_iff`), multiplication (`altProd_mul_altProd`), and
   inversion (`altProd_inv`) preserving the reducedness predicate `IsAltNormal`.
3. The specialized decomposition `yzAltProd` (`exists_yzAltProd_decomp`) and exact syllable
   lengths for repeating words `(y⁻¹ * u)^k` and `(u * y)^k`, as well as boundedness lemmas for
   length-$\le 2$ words and injectivity of `generalWord 1`.

## Main declarations

- `Papers.arxiv_2204_11308.countBoolRuns`, `Papers.arxiv_2204_11308.yzSyllableLength`:
  boolean-run counting and alternating $(y, \{z_i\})$-syllabic length.
- `Papers.arxiv_2204_11308.altProd`, `Papers.arxiv_2204_11308.IsAltNormal`,
  `Papers.arxiv_2204_11308.altProd_eq_iff`, `Papers.arxiv_2204_11308.altProd_mul_altProd`,
  `Papers.arxiv_2204_11308.altProd_inv`: general alternating normal form in free groups.
- `Papers.arxiv_2204_11308.yzAltProd`,
  `Papers.arxiv_2204_11308.exists_yzAltProd_decomp`: alternating $(y, \{z_i\})$-decomposition
  of elements of $\mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$.
- `Papers.arxiv_2204_11308.yzSyllableLength_inv_y_mul_param_pow`,
  `Papers.arxiv_2204_11308.yzSyllableLength_param_mul_y_pow`,
  `Papers.arxiv_2204_11308.generalWord_one_injective`: syllable-length computations and
  normal-form injectivity.

## Source correspondence

`main.tex`:
- Section 2 (lines 105--107): reduced alternating representation of $w(y, z)$ and its syllabic
  length $|w(y, z)|$.
- Section 2 Case 5 and Section 3 (lines 327--347): repeating words $(y^{-1} u)^k$ and $(u y)^k$
  of syllabic length $2k \ge 4$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_11308

/-! ### Section 1: Run Counting and Alternating $(y, H)$-Syllabic Length -/

/-- Number of maximal contiguous constant runs in a list of booleans. -/
@[expose] def countBoolRuns : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | b₁ :: b₂ :: bs => (if b₁ == b₂ then 0 else 1) + countBoolRuns (b₂ :: bs)

/-- `countBoolRuns` on the empty list is `0`. -/
@[simp, grind =] theorem countBoolRuns_nil : countBoolRuns [] = 0 := rfl

/-- `countBoolRuns` on a singleton list is `1`. -/
@[simp, grind =] theorem countBoolRuns_singleton (b : Bool) : countBoolRuns [b] = 1 := rfl

/-- Two-element recursion step for `countBoolRuns`. -/
theorem countBoolRuns_cons_cons (b₁ b₂ : Bool) (bs : List Bool) :
    countBoolRuns (b₁ :: b₂ :: bs) =
      (if b₁ == b₂ then 0 else 1) + countBoolRuns (b₂ :: bs) := rfl

private theorem countBoolRuns_eq_one_of_forall_eq {L : List Bool} {b : Bool}
    (hne : L ≠ []) (hb : ∀ x ∈ L, x = b) : countBoolRuns L = 1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    have ha := hb a List.mem_cons_self; subst ha; cases tl with
    | nil => rfl
    | cons a₂ tl' =>
      have ha₂ := hb a₂ (List.mem_cons_of_mem _ List.mem_cons_self); subst ha₂
      simpa [countBoolRuns_cons_cons] using
        ih (List.cons_ne_nil _ _) (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx))

private theorem countBoolRuns_append_of_getLast_ne_head {L₁ L₂ : List Bool} {b₁ b₂ : Bool}
    (h₁ : L₁.getLast? = some b₁) (h₂ : L₂.head? = some b₂) (hne : b₁ ≠ b₂) :
    countBoolRuns (L₁ ++ L₂) = countBoolRuns L₁ + countBoolRuns L₂ := by
  induction L₁ with
  | nil => simp at h₁
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h₁; subst h₁
      obtain ⟨cs, rfl⟩ := List.head?_eq_some_iff.mp h₂
      rw [List.singleton_append, countBoolRuns_cons_cons, beq_false_of_ne hne]; simp
    | cons a₂ tl' =>
      change countBoolRuns (a :: (a₂ :: (tl' ++ L₂))) = _
      rw [countBoolRuns_cons_cons, ← List.cons_append, ih (by simpa using h₁),
        countBoolRuns_cons_cons, Nat.add_assoc]

private theorem countBoolRuns_append_pair (xs : List Bool) (b a : Bool) :
    countBoolRuns (xs ++ [b, a]) = countBoolRuns (xs ++ [b]) + (if b == a then 0 else 1) := by
  induction xs with
  | nil => simp [countBoolRuns_cons_cons, Nat.add_comm]
  | cons x tl ih =>
    cases tl with
    | nil => simp [countBoolRuns_cons_cons, Nat.add_assoc, Nat.add_comm 1]
    | cons y tl' =>
      change countBoolRuns (x :: y :: (tl' ++ [b, a])) =
        countBoolRuns (x :: y :: (tl' ++ [b])) + (if b == a then 0 else 1)
      rw [countBoolRuns_cons_cons, countBoolRuns_cons_cons, ← List.cons_append, ← List.cons_append,
        ih, Nat.add_assoc]

private theorem countBoolRuns_reverse (L : List Bool) :
    countBoolRuns L.reverse = countBoolRuns L := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      rw [show (a :: b :: bs).reverse = bs.reverse ++ [b, a] by
        simp [List.reverse_cons, List.append_assoc], countBoolRuns_append_pair,
        ← List.reverse_cons (a := b), ih, countBoolRuns_cons_cons, BEq.comm, Nat.add_comm]

/-- Alternating syllable length of $w \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$ with respect to
the free-product decomposition $\langle y \rangle * \mathrm{FreeGroup}(\mathrm{Fin}\,n)$, counting
maximal contiguous runs of $y = \mathrm{of}\,0$ versus parameter letters $z_1, \dots, z_n$ in the
reduced word `w.toWord`. -/
@[expose] def yzSyllableLength {n : ℕ} (w : FreeGroup (Fin (n + 1))) : ℕ :=
  countBoolRuns (w.toWord.map fun l ↦ decide (l.1 = 0))

/-- Definitional equality for `yzSyllableLength`. -/
theorem yzSyllableLength_def {n : ℕ} (w : FreeGroup (Fin (n + 1))) :
    yzSyllableLength w = countBoolRuns (w.toWord.map fun l ↦ decide (l.1 = 0)) := rfl

/-- The trivial word $1$ has `yzSyllableLength` equal to `0`. -/
@[simp, grind =] theorem yzSyllableLength_one (n : ℕ) :
    yzSyllableLength (1 : FreeGroup (Fin (n + 1))) = 0 := rfl

/-- Inversion preserves `yzSyllableLength`. -/
@[simp, grind =] theorem yzSyllableLength_inv {n : ℕ} (w : FreeGroup (Fin (n + 1))) :
    yzSyllableLength w⁻¹ = yzSyllableLength w := by
  rw [yzSyllableLength_def, yzSyllableLength_def, FreeGroup.toWord_inv, FreeGroup.invRev,
    List.map_reverse, List.map_map]
  exact countBoolRuns_reverse _

private theorem toWord_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : β → α} (hf : Function.Injective f) (x : FreeGroup β) :
    (FreeGroup.map f x).toWord = x.toWord.map (fun p ↦ (f p.1, p.2)) := by
  have hred : FreeGroup.IsReduced (x.toWord.map fun p ↦ (f p.1, p.2)) := by
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact FreeGroup.isReduced_toWord.imp fun _ _ h hab ↦ h (hf hab)
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.map.mk, FreeGroup.toWord_mk,
    hred.reduce_eq]

/-- Pure nonzero power of $y = \mathrm{of}\,0$ has `yzSyllableLength` equal to `1`. -/
theorem yzSyllableLength_of_zero_zpow {n : ℕ} {q : ℤ} (hq : q ≠ 0) :
    yzSyllableLength ((FreeGroup.of 0 : FreeGroup (Fin (n + 1))) ^ q) = 1 := by
  rw [yzSyllableLength_def, FreeGroup.toWord_of_zpow, List.map_replicate]
  exact countBoolRuns_eq_one_of_forall_eq (by simp [hq]) fun _ hx ↦ List.eq_of_mem_replicate hx

/-- Any power of $y = \mathrm{of}\,0$ has `yzSyllableLength` at most `1`. -/
theorem yzSyllableLength_of_zero_zpow_le_one (n : ℕ) (q : ℤ) :
    yzSyllableLength ((FreeGroup.of 0 : FreeGroup (Fin (n + 1))) ^ q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [yzSyllableLength_of_zero_zpow hq]

/-- Nontrivial pure parameter word `paramToYZ n u` ($u \ne 1$) has `yzSyllableLength` equal to
`1`. -/
theorem yzSyllableLength_paramToYZ {n : ℕ} {u : FreeGroup (Fin n)} (hu : u ≠ 1) :
    yzSyllableLength (paramToYZ n u) = 1 := by
  rw [yzSyllableLength_def, paramToYZ_def, toWord_map_of_injective (Fin.succ_injective _),
    List.map_map]
  refine countBoolRuns_eq_one_of_forall_eq (b := false) (by simp [hu]) ?_
  simp only [List.mem_map, Function.comp_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Fin.succ_ne_zero, decide_false, implies_true]

/-- Any pure parameter word `paramToYZ n u` has `yzSyllableLength` at most `1`. -/
theorem yzSyllableLength_paramToYZ_le_one {n : ℕ} (u : FreeGroup (Fin n)) :
    yzSyllableLength (paramToYZ n u) ≤ 1 := by
  by_cases hu : u = 1
  · simp [hu]
  · rw [yzSyllableLength_paramToYZ hu]

/-! ### Section 2: General Alternating Free-Product Normal Form
$\mathrm{map}(\iota) * \langle a_0 \rangle$ -/

/-- Alternating free-product word
$\mathrm{map}(\iota)(m_0) \prod_i a_0^{e_i} \mathrm{map}(\iota)(m_i)$ in `FreeGroup α` for an
embedding $\iota : \beta \to \alpha$ and distinguished letter $a_0 \in \alpha$. -/
@[expose] def altProd {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    (s : List (ℤ × FreeGroup β)) : FreeGroup α :=
  FreeGroup.map ι m₀ * (s.map fun p ↦ FreeGroup.of a₀ ^ p.1 * FreeGroup.map ι p.2).prod

/-- Definitional equality for `altProd`. -/
theorem altProd_def {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    (s : List (ℤ × FreeGroup β)) :
    altProd ι a₀ m₀ s =
      FreeGroup.map ι m₀ *
        (s.map fun p ↦ FreeGroup.of a₀ ^ p.1 * FreeGroup.map ι p.2).prod := rfl

/-- Evaluation of `altProd` on an empty syllable list. -/
@[simp, grind =] theorem altProd_nil {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β) :
    altProd ι a₀ m₀ [] = FreeGroup.map ι m₀ := by simp [altProd]

/-- Evaluation of `altProd` on a nonempty syllable list `p :: s`. -/
@[simp, grind =] theorem altProd_cons {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    (p : ℤ × FreeGroup β) (s : List (ℤ × FreeGroup β)) :
    altProd ι a₀ m₀ (p :: s) =
      FreeGroup.map ι m₀ * FreeGroup.of a₀ ^ p.1 * altProd ι a₀ p.2 s := by
  simp [altProd, mul_assoc]

/-- Reducedness condition for an alternating syllable list `s : List (ℤ × FreeGroup β)`: all
$a_0$-exponents are nonzero and all internal $\beta$-factors (`s.dropLast`) are nontrivial. -/
@[expose] def IsAltNormal {β : Type*} (s : List (ℤ × FreeGroup β)) : Prop :=
  (∀ p ∈ s, p.1 ≠ 0) ∧ ∀ p ∈ s.dropLast, p.2 ≠ 1

/-- Definitional equality for `IsAltNormal`. -/
theorem isAltNormal_def {β : Type*} (s : List (ℤ × FreeGroup β)) :
    IsAltNormal s = ((∀ p ∈ s, p.1 ≠ 0) ∧ ∀ p ∈ s.dropLast, p.2 ≠ 1) := rfl

/-- The empty syllable list is `IsAltNormal`. -/
@[simp] theorem isAltNormal_nil {β : Type*} :
    IsAltNormal ([] : List (ℤ × FreeGroup β)) := ⟨by simp, by simp⟩

/-- A singleton syllable `[(e, m)]` is `IsAltNormal` whenever `e ≠ 0`. -/
theorem isAltNormal_singleton {β : Type*} {e : ℤ} (he : e ≠ 0) (m : FreeGroup β) :
    IsAltNormal [(e, m)] := ⟨by simpa using he, by simp⟩

/-- Characterization of `IsAltNormal (p :: s)`. -/
theorem isAltNormal_cons {β : Type*} {p : ℤ × FreeGroup β} {s : List (ℤ × FreeGroup β)} :
    IsAltNormal (p :: s) ↔ p.1 ≠ 0 ∧ (s ≠ [] → p.2 ≠ 1) ∧ IsAltNormal s := by
  cases s with
  | nil => simp [IsAltNormal]
  | cons q tl => simp [IsAltNormal, forall_eq_or_imp]; tauto

private def altWord {α β : Type*} [DecidableEq α] (ι : β → α) (a₀ : α)
    (m₀ : FreeGroup β) (s : List (ℤ × FreeGroup β)) : List (α × Bool) :=
  (FreeGroup.map ι m₀).toWord ++
    (s.map fun p ↦ (FreeGroup.of a₀ ^ p.1).toWord ++ (FreeGroup.map ι p.2).toWord).flatten

@[simp] private theorem altWord_nil {α β : Type*} [DecidableEq α]
    (ι : β → α) (a₀ : α) (m₀ : FreeGroup β) :
    altWord ι a₀ m₀ [] = (FreeGroup.map ι m₀).toWord := by simp [altWord]

private theorem altWord_cons {α β : Type*} [DecidableEq α]
    (ι : β → α) (a₀ : α) (m₀ : FreeGroup β) (p : ℤ × FreeGroup β) (s : List (ℤ × FreeGroup β)) :
    altWord ι a₀ m₀ (p :: s) =
      (FreeGroup.map ι m₀).toWord ++ (FreeGroup.of a₀ ^ p.1).toWord ++ altWord ι a₀ p.2 s := by
  simp [altWord, List.append_assoc]

private theorem fst_ne_of_mem_toWord_map {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    {m : FreeGroup β} {l : α × Bool} (hl : l ∈ (FreeGroup.map ι m).toWord) :
    l.1 ≠ a₀ := by
  classical
  rw [toWord_map_of_injective hι, List.mem_map] at hl; obtain ⟨q, _, rfl⟩ := hl; exact ha₀ q.1

private theorem isReduced_append_of_boundary {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hb : ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, x.1 ≠ y.1) :
    FreeGroup.IsReduced (L₁ ++ L₂) :=
  List.isChain_append.mpr ⟨h₁, h₂, fun x hx y hy hxy ↦ absurd hxy (hb x hx y hy)⟩

private theorem altWord_head_fst {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    {m₀ : FreeGroup β} {s : List (ℤ × FreeGroup β)} (hm₀ : m₀ = 1 → s = []) :
    ∀ y ∈ (altWord ι a₀ m₀ s).head?, y.1 ≠ a₀ := by
  by_cases hm : m₀ = 1
  · simp [hm, hm₀ hm]
  · have hne : (FreeGroup.map ι m₀).toWord ≠ [] := by
      simp [FreeGroup.toWord_eq_nil_iff, (FreeGroup.map_injective hι).eq_iff' (map_one _), hm]
    intro y hy; rw [altWord, List.head?_append_of_ne_nil _ hne] at hy
    exact fst_ne_of_mem_toWord_map hι ha₀ (List.mem_of_head? hy)

private theorem isReduced_altWord {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    (m₀ : FreeGroup β) {s : List (ℤ × FreeGroup β)} (hs : IsAltNormal s) :
    FreeGroup.IsReduced (altWord ι a₀ m₀ s) := by
  induction s generalizing m₀ with
  | nil => rw [altWord_nil]; exact FreeGroup.isReduced_toWord
  | cons p tl ih =>
    obtain ⟨hp1, hp2, htl⟩ := isAltNormal_cons.mp hs
    rw [altWord_cons, List.append_assoc]
    refine isReduced_append_of_boundary FreeGroup.isReduced_toWord ?_ ?_
    · refine isReduced_append_of_boundary FreeGroup.isReduced_toWord (ih p.2 htl) fun x hx y hy ↦ ?_
      rw [FreeGroup.toWord_of_zpow] at hx
      rw [List.eq_of_mem_replicate (List.mem_of_getLast? hx)]
      exact (altWord_head_fst hι ha₀ (fun hm ↦ by by_contra hne; exact hp2 hne hm) y hy).symm
    · intro x hx y hy
      rw [List.head?_append_of_ne_nil _ (by simp [hp1]), FreeGroup.toWord_of_zpow] at hy
      rw [List.eq_of_mem_replicate (List.mem_of_head? hy)]
      exact fst_ne_of_mem_toWord_map hι ha₀ (List.mem_of_getLast? hx)

private theorem mk_altWord {α β : Type*} [DecidableEq α]
    (ι : β → α) (a₀ : α) (m₀ : FreeGroup β) (s : List (ℤ × FreeGroup β)) :
    FreeGroup.mk (altWord ι a₀ m₀ s) = altProd ι a₀ m₀ s := by
  induction s generalizing m₀ with
  | nil => simp [altWord, FreeGroup.mk_toWord]
  | cons p tl ih =>
    rw [altWord_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
      FreeGroup.mk_toWord, ih, altProd_cons]

private theorem toWord_altProd {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    (m₀ : FreeGroup β) {s : List (ℤ × FreeGroup β)} (hs : IsAltNormal s) :
    (altProd ι a₀ m₀ s).toWord = altWord ι a₀ m₀ s := by
  rw [← mk_altWord, FreeGroup.toWord_mk, (isReduced_altWord hι ha₀ m₀ hs).reduce_eq]

private theorem takeWhile_ne_altWord_cons {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    (m₀ : FreeGroup β) {p : ℤ × FreeGroup β} {s : List (ℤ × FreeGroup β)} (hp : p.1 ≠ 0) :
    (altWord ι a₀ m₀ (p :: s)).takeWhile (fun l ↦ decide (l.1 ≠ a₀)) =
      (FreeGroup.map ι m₀).toWord := by
  rw [altWord_cons, List.append_assoc, List.takeWhile_append_of_pos]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hp)
    rw [FreeGroup.toWord_of_zpow, hk, List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp
  · intro l hl; simp [fst_ne_of_mem_toWord_map hι ha₀ hl]

private theorem takeWhile_eq_zpow_altWord {α β : Type*} [DecidableEq α]
    {ι : β → α} {a₀ : α} (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    {e : ℤ} {m₁ : FreeGroup β} {s : List (ℤ × FreeGroup β)} (hm₁ : s ≠ [] → m₁ ≠ 1) :
    ((FreeGroup.of a₀ ^ e).toWord ++ altWord ι a₀ m₁ s).takeWhile (fun l ↦ decide (l.1 = a₀)) =
      (FreeGroup.of a₀ ^ e).toWord := by
  rw [List.takeWhile_append_of_pos]
  · suffices (altWord ι a₀ m₁ s).takeWhile (fun l ↦ decide (l.1 = a₀)) = [] by simp [this]
    cases h : altWord ι a₀ m₁ s with
    | nil => rfl
    | cons hd tl =>
      simp [altWord_head_fst hι ha₀ (fun hm ↦ by by_contra hne; exact hm₁ hne hm) hd
        (by rw [h]; rfl)]
  · intro l hl; rw [FreeGroup.toWord_of_zpow] at hl; rw [List.eq_of_mem_replicate hl]; simp

private theorem altProd_nil_ne_cons {α β : Type*} {ι : β → α} {a₀ : α}
    (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀) (m₀ m₀' : FreeGroup β)
    {q : ℤ × FreeGroup β} {tl' : List (ℤ × FreeGroup β)} (hs' : IsAltNormal (q :: tl')) :
    altProd ι a₀ m₀ [] ≠ altProd ι a₀ m₀' (q :: tl') := by
  classical
  intro heq; obtain ⟨hq1, _, _⟩ := isAltNormal_cons.mp hs'
  have hw := congrArg FreeGroup.toWord heq
  rw [toWord_altProd hι ha₀ _ isAltNormal_nil, toWord_altProd hι ha₀ _ hs', altWord_nil,
    altWord_cons] at hw
  have hmem : (a₀, decide (0 ≤ q.1)) ∈ (FreeGroup.map ι m₀).toWord := by
    rw [hw, List.mem_append, List.mem_append]; refine Or.inl (Or.inr ?_)
    rw [FreeGroup.toWord_of_zpow]; exact List.mem_replicate.mpr ⟨Int.natAbs_ne_zero.mpr hq1, rfl⟩
  exact fst_ne_of_mem_toWord_map hι ha₀ hmem rfl

/-- Uniqueness of normal-form alternating products `altProd ι a₀ m₀ s` when `ι` is injective and
avoids `a₀`. -/
theorem altProd_eq_iff {α β : Type*} {ι : β → α} {a₀ : α}
    (hι : Function.Injective ι) (ha₀ : ∀ y, ι y ≠ a₀)
    {m₀ m₀' : FreeGroup β} {s s' : List (ℤ × FreeGroup β)}
    (hs : IsAltNormal s) (hs' : IsAltNormal s') :
    altProd ι a₀ m₀ s = altProd ι a₀ m₀' s' ↔ m₀ = m₀' ∧ s = s' := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  induction s generalizing m₀ m₀' s' with
  | nil =>
    cases s' with
    | nil => exact ⟨FreeGroup.map_injective hι (by simpa using heq), rfl⟩
    | cons q tl' => exact absurd heq (altProd_nil_ne_cons hι ha₀ m₀ m₀' hs')
  | cons p tl ih =>
    obtain ⟨hp1, hp2, htl⟩ := isAltNormal_cons.mp hs
    cases s' with
    | nil => exact absurd heq.symm (altProd_nil_ne_cons hι ha₀ m₀' m₀ hs)
    | cons q tl' =>
      obtain ⟨hq1, hq2, htl'⟩ := isAltNormal_cons.mp hs'
      have hw := congrArg FreeGroup.toWord heq
      rw [toWord_altProd hι ha₀ _ hs, toWord_altProd hι ha₀ _ hs'] at hw
      have htake := congrArg (List.takeWhile (fun l ↦ decide (l.1 ≠ a₀))) hw
      rw [takeWhile_ne_altWord_cons hι ha₀ _ hp1, takeWhile_ne_altWord_cons hι ha₀ _ hq1] at htake
      have hm₀ : m₀ = m₀' := FreeGroup.map_injective hι (FreeGroup.toWord_injective htake)
      subst hm₀; rw [altWord_cons, altWord_cons, List.append_assoc, List.append_assoc] at hw
      have htake2 := congrArg (List.takeWhile (fun l ↦ decide (l.1 = a₀)))
        (List.append_cancel_left hw)
      rw [takeWhile_eq_zpow_altWord hι ha₀ hp2, takeWhile_eq_zpow_altWord hι ha₀ hq2] at htake2
      have hzpow : (FreeGroup.of a₀ : FreeGroup α) ^ p.1 = FreeGroup.of a₀ ^ q.1 :=
        FreeGroup.toWord_injective htake2
      have hpq1 : p.1 = q.1 := by
        simpa [sub_eq_zero] using congrArg FreeGroup.norm
          (show (FreeGroup.of a₀ : FreeGroup α) ^ (p.1 - q.1) = 1 by
            rw [zpow_sub, hzpow, mul_inv_cancel])
      rw [altProd_cons, altProd_cons, hpq1, mul_right_inj] at heq
      obtain ⟨hpq2, htls⟩ := ih htl htl' heq
      exact ⟨rfl, Prod.ext hpq1 hpq2 ▸ htls ▸ rfl⟩

/-! ### Section 3: Algebraic Operations on `altProd` (Product and Inverse) -/

/-- Updates the $\beta$-factor of the last entry of a syllable list. -/
@[expose] def modifyLast {β : Type*} (s : List (ℤ × FreeGroup β))
    (f : FreeGroup β → FreeGroup β) : List (ℤ × FreeGroup β) :=
  match s with | [] => [] | [p] => [(p.1, f p.2)] | p :: q :: tl => p :: modifyLast (q :: tl) f

/-- Evaluation of `modifyLast` on `[]`. -/
@[simp] theorem modifyLast_nil {β : Type*} (f : FreeGroup β → FreeGroup β) :
    modifyLast [] f = [] := rfl

/-- Evaluation of `modifyLast` on a singleton list `[p]`. -/
@[simp] theorem modifyLast_singleton {β : Type*} (p : ℤ × FreeGroup β)
    (f : FreeGroup β → FreeGroup β) : modifyLast [p] f = [(p.1, f p.2)] := rfl

/-- Evaluation of `modifyLast` on `p :: q :: tl`. -/
@[simp] theorem modifyLast_cons_cons {β : Type*} (p q : ℤ × FreeGroup β)
    (tl : List (ℤ × FreeGroup β)) (f : FreeGroup β → FreeGroup β) :
    modifyLast (p :: q :: tl) f = p :: modifyLast (q :: tl) f := rfl

/-- `modifyLast` preserves list length. -/
@[simp] theorem modifyLast_length {β : Type*} (s : List (ℤ × FreeGroup β))
    (f : FreeGroup β → FreeGroup β) : (modifyLast s f).length = s.length := by
  induction s with
  | nil => rfl
  | cons p tl ih => cases tl with | nil => rfl | cons q tl' => simp [modifyLast, ih]

/-- `modifyLast s f` is nonempty whenever `s` is nonempty. -/
theorem modifyLast_ne_nil {β : Type*} {s : List (ℤ × FreeGroup β)} (hs : s ≠ [])
    (f : FreeGroup β → FreeGroup β) : modifyLast s f ≠ [] := fun h ↦
  hs (List.length_eq_zero_iff.mp (by rw [← modifyLast_length s f, h]; rfl))

/-- `modifyLast` preserves `IsAltNormal`. -/
theorem isAltNormal_modifyLast {β : Type*} {s : List (ℤ × FreeGroup β)}
    (hs : IsAltNormal s) (f : FreeGroup β → FreeGroup β) : IsAltNormal (modifyLast s f) := by
  induction s with
  | nil => exact isAltNormal_nil
  | cons p tl ih =>
    obtain ⟨hp1, hp2, htl⟩ := isAltNormal_cons.mp hs
    cases tl with
    | nil => exact isAltNormal_singleton hp1 (f p.2)
    | cons q tl' => exact isAltNormal_cons.mpr ⟨hp1, fun _ ↦ hp2 (List.cons_ne_nil _ _), ih htl⟩

/-- The last entry of `modifyLast s f` is `(s.getLast hs).1` paired with `f (s.getLast hs).2`. -/
theorem getLast_modifyLast {β : Type*} {s : List (ℤ × FreeGroup β)} (hs : s ≠ [])
    (f : FreeGroup β → FreeGroup β) :
    (modifyLast s f).getLast (modifyLast_ne_nil hs f) =
      ((s.getLast hs).1, f (s.getLast hs).2) := by
  induction s with
  | nil => exact absurd rfl hs
  | cons p tl ih =>
    cases tl with
    | nil => rfl
    | cons q tl' =>
      simpa [modifyLast, List.getLast_cons (modifyLast_ne_nil (List.cons_ne_nil q tl') f),
        List.getLast_cons (List.cons_ne_nil q tl')] using ih (List.cons_ne_nil q tl')

/-- Left multiplication of `altProd` by an embedded factor `FreeGroup.map ι x`. -/
theorem map_mul_altProd {α β : Type*} (ι : β → α) (a₀ : α) (x m₀ : FreeGroup β)
    (s : List (ℤ × FreeGroup β)) :
    FreeGroup.map ι x * altProd ι a₀ m₀ s = altProd ι a₀ (x * m₀) s := by simp [altProd, mul_assoc]

/-- Product of two `altProd` words when the left syllable list is nonempty. -/
theorem altProd_mul_altProd {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    {s₁ : List (ℤ × FreeGroup β)} (hs₁ : s₁ ≠ []) (m₀' : FreeGroup β)
    (s₂ : List (ℤ × FreeGroup β)) :
    altProd ι a₀ m₀ s₁ * altProd ι a₀ m₀' s₂ =
      altProd ι a₀ m₀ (modifyLast s₁ (· * m₀') ++ s₂) := by
  induction s₁ generalizing m₀ with
  | nil => exact absurd rfl hs₁
  | cons p tl ih =>
    cases tl with
    | nil => simp [modifyLast, altProd, mul_assoc]
    | cons q tl' =>
      rw [altProd_cons, mul_assoc, ih p.2 (List.cons_ne_nil q tl'), modifyLast, List.cons_append,
        altProd_cons]

/-- Right multiplication of a nonempty `altProd` word by `FreeGroup.map ι y`. -/
theorem altProd_mul_map {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    {s : List (ℤ × FreeGroup β)} (hs : s ≠ []) (y : FreeGroup β) :
    altProd ι a₀ m₀ s * FreeGroup.map ι y = altProd ι a₀ m₀ (modifyLast s (· * y)) := by
  simpa using altProd_mul_altProd ι a₀ m₀ hs y []

/-- Concatenating two `IsAltNormal` nonempty lists stays `IsAltNormal` when the seam factor is
nontrivial. -/
theorem isAltNormal_append_of_seam {β : Type*} {s₁ s₂ : List (ℤ × FreeGroup β)}
    (hs₁ : s₁ ≠ []) (hs₂ : s₂ ≠ []) (h₁ : IsAltNormal s₁) (h₂ : IsAltNormal s₂)
    (hseam : (s₁.getLast hs₁).2 ≠ 1) : IsAltNormal (s₁ ++ s₂) := by
  refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim (h₁.1 p) (h₂.1 p), fun p hp ↦ ?_⟩
  rw [List.dropLast_append_of_ne_nil hs₂] at hp
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · rw [← List.dropLast_append_getLast hs₁, List.mem_append, List.mem_singleton] at hp₁
    exact hp₁.elim (h₁.2 p) fun h ↦ h ▸ hseam
  · exact h₂.2 p hp₂

/-- Auxiliary inversion transform for the normal-form data `(m₀, s)` of an alternating word. -/
@[expose] def altInvAux {β : Type*} (m₀ : FreeGroup β) :
    List (ℤ × FreeGroup β) → FreeGroup β × List (ℤ × FreeGroup β)
  | [] => (m₀⁻¹, [])
  | (e, m₁) :: tl => let r := altInvAux m₁ tl; (r.1, r.2 ++ [(-e, m₀⁻¹)])

/-- Evaluation of `altInvAux` on `[]`. -/
@[simp] theorem altInvAux_nil {β : Type*} (m₀ : FreeGroup β) :
    altInvAux m₀ [] = (m₀⁻¹, []) := rfl

/-- Evaluation of `altInvAux` on `(e, m₁) :: tl`. -/
@[simp] theorem altInvAux_cons {β : Type*} (m₀ : FreeGroup β) (e : ℤ) (m₁ : FreeGroup β)
    (tl : List (ℤ × FreeGroup β)) :
    altInvAux m₀ ((e, m₁) :: tl) =
      ((altInvAux m₁ tl).1, (altInvAux m₁ tl).2 ++ [(-e, m₀⁻¹)]) := rfl

/-- Inverse of an `altProd` expressed via `altInvAux`. -/
theorem altProd_inv {α β : Type*} (ι : β → α) (a₀ : α) (m₀ : FreeGroup β)
    (s : List (ℤ × FreeGroup β)) :
    (altProd ι a₀ m₀ s)⁻¹ = altProd ι a₀ (altInvAux m₀ s).1 (altInvAux m₀ s).2 := by
  induction s generalizing m₀ with
  | nil => simp [altInvAux]
  | cons p tl ih =>
    rcases p with ⟨e, m₁⟩; rw [altProd_cons, mul_inv_rev, mul_inv_rev, ih m₁, ← zpow_neg, ← map_inv]
    change altProd ι a₀ (altInvAux m₁ tl).1 (altInvAux m₁ tl).2 *
        (FreeGroup.of a₀ ^ (-e) * FreeGroup.map ι m₀⁻¹) =
      altProd ι a₀ (altInvAux m₁ tl).1 ((altInvAux m₁ tl).2 ++ [(-e, m₀⁻¹)])
    cases (altInvAux m₁ tl).2 <;> simp [altProd, mul_assoc]

/-- Length preservation for the syllable list returned by `altInvAux`. -/
@[simp] theorem altInvAux_snd_length {β : Type*} (m₀ : FreeGroup β)
    (s : List (ℤ × FreeGroup β)) : (altInvAux m₀ s).2.length = s.length := by
  induction s generalizing m₀ with | nil => rfl | cons p tl ih => simp [altInvAux, ih]

/-- Nonemptiness of the syllable list returned by `altInvAux` when `s ≠ []`. -/
theorem altInvAux_snd_ne_nil {β : Type*} (m₀ : FreeGroup β)
    {s : List (ℤ × FreeGroup β)} (hs : s ≠ []) : (altInvAux m₀ s).2 ≠ [] := fun h ↦
  hs (List.length_eq_zero_iff.mp (by rw [← altInvAux_snd_length m₀ s, h]; rfl))

/-- Last entry of the syllable list returned by `altInvAux m₀ (p :: tl)`. -/
theorem altInvAux_getLast {β : Type*} (m₀ : FreeGroup β) (p : ℤ × FreeGroup β)
    (tl : List (ℤ × FreeGroup β)) (hne : (altInvAux m₀ (p :: tl)).2 ≠ []) :
    (altInvAux m₀ (p :: tl)).2.getLast hne = (-p.1, m₀⁻¹) := by
  rcases p with ⟨e, m₁⟩; simp [altInvAux]

/-- Leading $\beta$-factor returned by `altInvAux` when `s ≠ []`. -/
theorem altInvAux_fst_of_ne_nil {β : Type*} (m₀ : FreeGroup β)
    {s : List (ℤ × FreeGroup β)} (hs : s ≠ []) : (altInvAux m₀ s).1 = (s.getLast hs).2⁻¹ := by
  induction s generalizing m₀ with
  | nil => exact absurd rfl hs
  | cons p tl ih =>
    rcases p with ⟨e, m₁⟩; cases tl with
    | nil => rfl
    | cons q tl' =>
      simpa [altInvAux, List.getLast_cons (List.cons_ne_nil q tl')] using
        ih m₁ (List.cons_ne_nil q tl')

/-- `altInvAux` preserves `IsAltNormal`. -/
theorem isAltNormal_altInvAux {β : Type*} (m₀ : FreeGroup β)
    {s : List (ℤ × FreeGroup β)} (hs : IsAltNormal s) : IsAltNormal (altInvAux m₀ s).2 := by
  induction s generalizing m₀ with
  | nil => exact isAltNormal_nil
  | cons p tl ih =>
    rcases p with ⟨e, m₁⟩; obtain ⟨he, hm₁, htl⟩ := isAltNormal_cons.mp hs
    cases tl with
    | nil => exact isAltNormal_singleton (neg_ne_zero.mpr he) m₀⁻¹
    | cons q tl' =>
      change IsAltNormal ((altInvAux m₁ (q :: tl')).2 ++ [(-e, m₀⁻¹)])
      refine isAltNormal_append_of_seam (altInvAux_snd_ne_nil m₁ (List.cons_ne_nil q tl'))
        (List.cons_ne_nil _ _) (ih m₁ htl) (isAltNormal_singleton (neg_ne_zero.mpr he) m₀⁻¹) ?_
      rw [altInvAux_getLast]; exact inv_ne_one.mpr (hm₁ (List.cons_ne_nil q tl'))

/-! ### Section 4: Alternating $(y, H)$-Syllables in $\mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$ -/

/-- Alternating product $y^{q_0} u_1 y^{q_1} \cdots u_m y^{q_m}$ in
$\mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$, where $y = \mathrm{of}\,0$ and each parameter factor
$u_i \in \mathrm{FreeGroup}(\mathrm{Fin}\,n)$ is embedded via `paramToYZ n`. -/
@[expose] def yzAltProd {n : ℕ} (q₀ : ℤ) (s : List (FreeGroup (Fin n) × ℤ)) :
    FreeGroup (Fin (n + 1)) :=
  FreeGroup.of 0 ^ q₀ * (s.map fun p ↦ paramToYZ n p.1 * FreeGroup.of 0 ^ p.2).prod

/-- Definitional equality for `yzAltProd`. -/
theorem yzAltProd_def {n : ℕ} (q₀ : ℤ) (s : List (FreeGroup (Fin n) × ℤ)) :
    yzAltProd q₀ s =
      FreeGroup.of 0 ^ q₀ * (s.map fun p ↦ paramToYZ n p.1 * FreeGroup.of 0 ^ p.2).prod := rfl

/-- Evaluation of `yzAltProd q₀ []`. -/
@[simp, grind =] theorem yzAltProd_nil {n : ℕ} (q₀ : ℤ) :
    yzAltProd (n := n) q₀ [] = FreeGroup.of 0 ^ q₀ := by simp [yzAltProd]

/-- Evaluation of `yzAltProd q₀ (p :: s)`. -/
theorem yzAltProd_cons {n : ℕ} (q₀ : ℤ) (p : FreeGroup (Fin n) × ℤ)
    (s : List (FreeGroup (Fin n) × ℤ)) :
    yzAltProd q₀ (p :: s) =
      FreeGroup.of 0 ^ q₀ * (paramToYZ n p.1 * FreeGroup.of 0 ^ p.2) *
        (s.map fun q ↦ paramToYZ n q.1 * FreeGroup.of 0 ^ q.2).prod := by
  simp [yzAltProd, mul_assoc]

private def HasYZDecomp {n : ℕ} (w : FreeGroup (Fin (n + 1))) : Prop :=
  (∃ q : ℤ, w = FreeGroup.of 0 ^ q) ∨
    ∃ (q₀ : ℤ) (s : List (FreeGroup (Fin n) × ℤ)),
      s ≠ [] ∧ (∀ p ∈ s, p.1 ≠ 1) ∧ (∀ p ∈ s.dropLast, p.2 ≠ 0) ∧ w = yzAltProd q₀ s

private theorem hasYZDecomp_mul_of_zero_zpow {n : ℕ} (δ : ℤ) {w : FreeGroup (Fin (n + 1))}
    (hw : HasYZDecomp w) : HasYZDecomp (FreeGroup.of 0 ^ δ * w) := by
  rcases hw with ⟨q, rfl⟩ | ⟨q₀, s, hs_ne, hu, hq, rfl⟩
  · exact Or.inl ⟨δ + q, by simp [zpow_add]⟩
  · exact Or.inr ⟨δ + q₀, s, hs_ne, hu, hq, by simp [yzAltProd, zpow_add, mul_assoc]⟩

private theorem hasYZDecomp_mul_param {n : ℕ} {v : FreeGroup (Fin n)} (hv : v ≠ 1)
    {w : FreeGroup (Fin (n + 1))} (hw : HasYZDecomp w) : HasYZDecomp (paramToYZ n v * w) := by
  rcases hw with ⟨q, rfl⟩ | ⟨q₀, s, hs_ne, hu, hq, rfl⟩
  · exact Or.inr ⟨0, [(v, q)], List.cons_ne_nil _ _, by simpa using hv, by simp,
      by simp [yzAltProd]⟩
  · obtain ⟨p, tl, rfl⟩ := List.exists_cons_of_ne_nil hs_ne
    by_cases hq₀ : q₀ = 0
    · subst hq₀
      by_cases hvp : v * p.1 = 1
      · cases tl with
        | nil => exact Or.inl ⟨p.2, by simp [yzAltProd, ← mul_assoc, ← map_mul, hvp]⟩
        | cons p₂ tl' =>
          refine Or.inr ⟨p.2, p₂ :: tl', List.cons_ne_nil _ _,
            fun x hx ↦ hu x (List.mem_cons_of_mem _ hx), fun x hx ↦ hq x (by simp [hx]), ?_⟩
          have hc : paramToYZ n v * (paramToYZ n p.1 * FreeGroup.of 0 ^ p.2) =
              FreeGroup.of 0 ^ p.2 := by rw [← mul_assoc, ← map_mul, hvp, map_one, one_mul]
          simp only [yzAltProd, zpow_zero, one_mul, List.map_cons, List.prod_cons]
          rw [← mul_assoc (paramToYZ n v), hc]
      · refine Or.inr ⟨0, (v * p.1, p.2) :: tl, List.cons_ne_nil _ _,
          fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hvp)
            (fun hx' ↦ hu x (List.mem_cons_of_mem _ hx')), ?_,
          by simp [yzAltProd, map_mul, mul_assoc]⟩
        cases tl with
        | nil => simp
        | cons p₂ tl' =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hq p (by simp)
          · exact hq x (by simp [hx'])
    · refine Or.inr ⟨0, (v, q₀) :: p :: tl, List.cons_ne_nil _ _,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hv) (hu x), ?_,
        by simp [yzAltProd, mul_assoc]⟩
      intro x hx; rcases List.mem_cons.mp (by simpa using hx) with rfl | hx'
      · exact hq₀
      · exact hq x hx'

/-- Every $w \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$ is either a pure power $y^q$ of
$y = \mathrm{of}\,0$, or an alternating normal-form product `yzAltProd q₀ s` with $s \ne []$,
all parameter syllables $u_i \ne 1$, and all internal $y$-exponents $q_1, \dots, q_{m-1} \ne 0$. -/
theorem exists_yzAltProd_decomp {n : ℕ} (w : FreeGroup (Fin (n + 1))) :
    (∃ q : ℤ, w = FreeGroup.of 0 ^ q) ∨
      ∃ (q₀ : ℤ) (s : List (FreeGroup (Fin n) × ℤ)),
        s ≠ [] ∧ (∀ p ∈ s, p.1 ≠ 1) ∧ (∀ p ∈ s.dropLast, p.2 ≠ 0) ∧ w = yzAltProd q₀ s := by
  suffices ∀ g w' : FreeGroup (Fin (n + 1)), HasYZDecomp w' → HasYZDecomp (g * w') by
    simpa [HasYZDecomp] using this w 1 (Or.inl ⟨0, by simp⟩)
  intro g; induction g with
  | one => intro w' hw'; simpa using hw'
  | of i =>
    intro w' hw'; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hasYZDecomp_mul_of_zero_zpow 1 hw'
    · exact hasYZDecomp_mul_param (FreeGroup.of_ne_one j) hw'
  | inv_of i _ =>
    intro w' hw'; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hasYZDecomp_mul_of_zero_zpow (-1) hw'
    · exact hasYZDecomp_mul_param (inv_ne_one.mpr (FreeGroup.of_ne_one j)) hw'
  | mul g₁ g₂ ih₁ ih₂ => intro w' hw'; rw [mul_assoc]; exact ih₁ _ (ih₂ _ hw')

/-- Exact $(y, \{z_i\})$-syllable length of `(y⁻¹ * u)^k` for $u \ne 1$ and $k \ge 1$. -/
theorem yzSyllableLength_inv_y_mul_param_pow {n : ℕ} {u : FreeGroup (Fin n)} (hu : u ≠ 1) :
    ∀ k : ℕ, 1 ≤ k →
      yzSyllableLength (((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ k) = 2 * k := by
  intro k hk
  let s : List (ℤ × FreeGroup (Fin n)) := List.replicate k (-1, u)
  have hs : IsAltNormal s := ⟨fun p hp ↦ by rw [List.eq_of_mem_replicate hp]; simp,
    fun p hp ↦ by rw [List.eq_of_mem_replicate (List.mem_of_mem_dropLast hp)]; exact hu⟩
  have hprod : ((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ k = altProd Fin.succ 0 1 s := by
    simp [altProd, s, paramToYZ_def, List.map_replicate]
  rw [hprod, yzSyllableLength_def, toWord_altProd (Fin.succ_injective _) Fin.succ_ne_zero 1 hs]
  suffices ∀ m : ℕ, 1 ≤ m →
      countBoolRuns ((altWord Fin.succ 0 1 (List.replicate m (-1, u))).map
        fun l ↦ decide (l.1 = 0)) = 2 * m from this k hk
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    have hu_ne : (FreeGroup.map Fin.succ u).toWord ≠ [] := by
      simp [FreeGroup.toWord_eq_nil_iff,
        (FreeGroup.map_injective (Fin.succ_injective _)).eq_iff' (map_one _), hu]
    have h1 : countBoolRuns (((FreeGroup.of (0 : Fin (n + 1)) ^ (-1 : ℤ)).toWord ++
        (FreeGroup.map Fin.succ u).toWord).map fun l ↦ decide (l.1 = 0)) = 2 := by
      rw [List.map_append]
      have hy : ((FreeGroup.of (0 : Fin (n + 1)) ^ (-1 : ℤ)).toWord.map
          fun l ↦ decide (l.1 = 0)) = [true] := rfl
      have hpar : countBoolRuns ((FreeGroup.map Fin.succ u).toWord.map
          fun l ↦ decide (l.1 = 0)) = 1 := yzSyllableLength_paramToYZ hu
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hu_ne
      have hhd := decide_eq_false (fst_ne_of_mem_toWord_map (Fin.succ_injective _) Fin.succ_ne_zero
        (hcons ▸ List.mem_cons_self))
      rw [hy, countBoolRuns_append_of_getLast_ne_head (b₁ := true) (b₂ := false) rfl
        (by simp [hcons, hhd]) (by decide), countBoolRuns_singleton, hpar]
    cases m with
    | zero =>
      change countBoolRuns ((altWord Fin.succ 0 1 [(-1, u)]).map fun l ↦ decide (l.1 = 0)) = 2
      rw [altWord_cons, map_one, FreeGroup.toWord_one, List.nil_append, altWord_nil]
      simpa [map_one] using h1
    | succ m' =>
      rw [List.replicate_succ, altWord_cons, map_one, FreeGroup.toWord_one, List.nil_append,
        List.map_append]
      have htail_eq : altWord Fin.succ 0 u (List.replicate (m' + 1) (-1, u)) =
          (FreeGroup.map Fin.succ u).toWord ++
            altWord Fin.succ 0 1 (List.replicate (m' + 1) (-1, u)) := by simp [altWord]
      rw [htail_eq, List.map_append, ← List.append_assoc, ← List.map_append]
      obtain ⟨lastL, hlastL⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hu_ne)
      have hlast_f := decide_eq_false (fst_ne_of_mem_toWord_map (Fin.succ_injective _)
        Fin.succ_ne_zero (List.mem_of_getLast? hlastL))
      rw [countBoolRuns_append_of_getLast_ne_head (b₁ := false) (b₂ := true)]
      · rw [h1, ih (Nat.succ_pos m')]; omega
      · rw [List.getLast?_map, List.getLast?_append_of_ne_nil _ hu_ne, hlastL]; simp [hlast_f]
      · rw [List.replicate_succ, altWord_cons]; rfl
      · decide

/-- Exact $(y, \{z_i\})$-syllable length of `(u * y)^k` for $u \ne 1$ and $k \ge 1$. -/
theorem yzSyllableLength_param_mul_y_pow {n : ℕ} {u : FreeGroup (Fin n)} (hu : u ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) : yzSyllableLength ((paramToYZ n u * FreeGroup.of 0) ^ k) = 2 * k := by
  rw [← yzSyllableLength_inv, ← inv_pow, show (paramToYZ n u * FreeGroup.of 0)⁻¹ =
    (FreeGroup.of 0)⁻¹ * paramToYZ n u⁻¹ by rw [mul_inv_rev, map_inv]]
  exact yzSyllableLength_inv_y_mul_param_pow (inv_ne_one.mpr hu) k hk

/-- Two-syllable upper bound `yzSyllableLength (y⁻¹ * paramToYZ n u) ≤ 2`. -/
theorem yzSyllableLength_inv_y_mul_param_le_two {n : ℕ} (u : FreeGroup (Fin n)) :
    yzSyllableLength ((FreeGroup.of 0)⁻¹ * paramToYZ n u) ≤ 2 := by
  by_cases hu : u = 1
  · have h := yzSyllableLength_of_zero_zpow_le_one n (-1)
    simp only [zpow_neg, zpow_one] at h
    simp only [hu, map_one, mul_one, yzSyllableLength_inv] at h ⊢
    omega
  · rw [show ((FreeGroup.of 0 : FreeGroup (Fin (n + 1)))⁻¹ * paramToYZ n u) =
      ((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ 1 by simp]
    rw [yzSyllableLength_inv_y_mul_param_pow hu 1 le_rfl]

/-- Two-syllable upper bound `yzSyllableLength (paramToYZ n u * y) ≤ 2`. -/
theorem yzSyllableLength_param_mul_y_le_two {n : ℕ} (u : FreeGroup (Fin n)) :
    yzSyllableLength (paramToYZ n u * FreeGroup.of 0) ≤ 2 := by
  by_cases hu : u = 1
  · have h := yzSyllableLength_of_zero_zpow_le_one n 1
    simp only [zpow_one] at h
    simp only [hu, map_one, one_mul]
    omega
  · rw [show (paramToYZ n u * FreeGroup.of 0) = (paramToYZ n u * FreeGroup.of 0) ^ 1 by simp]
    rw [yzSyllableLength_param_mul_y_pow hu le_rfl]

/-- Injectivity of `generalWord 1` on `FreeGroup (Fin (n + 1))`. -/
theorem generalWord_one_injective (n : ℕ) :
    Function.Injective (generalWord (n := n) 1) := by
  intro w₁ w₂ heq
  have h1 : generalWord (n := n) 1 w₁ =
      altProd Fin.succ 0 (FreeGroup.of 0 * w₁⁻¹ * (FreeGroup.of 0)⁻¹) [(1, w₁)] := by
    rw [generalWord_def, altProd_cons, altProd_nil]
    simp [yzEmbed_def, genY_def, genX_def, mul_assoc]
  have h2 : generalWord (n := n) 1 w₂ =
      altProd Fin.succ 0 (FreeGroup.of 0 * w₂⁻¹ * (FreeGroup.of 0)⁻¹) [(1, w₂)] := by
    rw [generalWord_def, altProd_cons, altProd_nil]
    simp [yzEmbed_def, genY_def, genX_def, mul_assoc]
  rw [h1, h2] at heq
  have hiff := (altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
    (isAltNormal_singleton one_ne_zero w₁) (isAltNormal_singleton one_ne_zero w₂)).mp heq
  have hcons := congrArg List.head? hiff.2
  simpa using hcons

/-- `generalWord 1 w` is never equal to `coreWord n` (their $x$-exponents are $1$ and $-1$). -/
theorem generalWord_one_ne_coreWord {n : ℕ} (w : FreeGroup (Fin (n + 1))) :
    generalWord 1 w ≠ coreWord n := by
  intro heq
  have h1 : generalWord 1 w =
      altProd Fin.succ 0 (FreeGroup.of 0 * w⁻¹ * (FreeGroup.of 0)⁻¹) [(1, w)] := by
    rw [generalWord_def, altProd_cons, altProd_nil]
    simp [yzEmbed_def, genY_def, genX_def, mul_assoc]
  have h2 : coreWord n =
      altProd Fin.succ 0 (FreeGroup.of 0) [(-1, FreeGroup.of 0)] := by
    rw [coreWord_def, altProd_cons, altProd_nil]
    simp [genY_def, genX_def, mul_assoc]
  rw [h1, h2] at heq
  have hiff := (altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
    (isAltNormal_singleton one_ne_zero w) (isAltNormal_singleton (by decide) _)).mp heq
  have hcons := congrArg List.head? hiff.2
  simp at hcons

end Papers.arxiv_2204_11308
