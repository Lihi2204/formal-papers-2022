module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Contextual Grammars with Subregular Selection Languages

This module formalizes the foundational definitions of Section 2 of Dassow and Truthe,
*On the Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
Languages* (`arXiv:2208.14725`, `main.tex:186-629`):

- Languages over a finite alphabet `U : Finset α` inside `Language α`, word powers `wordPow`,
  and the 15 subregular language families (`FIN`, `MON`, `NIL`, `COMB`, `DEF`, `SUF`, `ORD`,
  `COMM`, `CIRC`, `NC`, `PS`, `UF`, `SLT k` for `k ≥ 1`, `SLTAll`, and `REG`), reusing
  `Mathlib.Computability.Language`, `Mathlib.Computability.DFA`,
  `Mathlib.Computability.RegularExpressions`, and `Cslib.Language.IsRegular`.
- Contextual grammars with selection (`ContextualGrammar`), external and internal derivation
  relations (`ExtStep`, `ExtDerives`, `IntStep`, `IntDerives`), generated language families
  `EC` and `IC` (both alphabet-indexed and class-level), and monotonicity
  (Lemma `l-context-gramm-monoton`, `main.tex:624-628`).
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## Words, Alphabets, and Powers -/

/-- The language `U*` of all finite words whose letters belong to a finite alphabet `U`. -/
def alphabetStar (U : Finset α) : Language α :=
  {w : List α | ∀ a ∈ w, a ∈ U}

/-- Predicate expressing that `L` is a language over the finite alphabet `U`, i.e., `L ⊆ U*`. -/
def OverAlphabet (U : Finset α) (L : Language α) : Prop :=
  ∀ w ∈ L, w ∈ alphabetStar U

/-- The `n`-fold concatenation `w^n` of a word `w`. -/
def wordPow (w : List α) (n : ℕ) : List α :=
  (List.replicate n w).flatten

/-- Incomparability of two sets (neither is a subset of the other). -/
def Incomparable {β : Type*} (X Y : Set β) : Prop :=
  ¬ (X ⊆ Y) ∧ ¬ (Y ⊆ X)

@[simp]
theorem mem_alphabetStar {U : Finset α} {w : List α} :
    w ∈ alphabetStar U ↔ ∀ a ∈ w, a ∈ U :=
  Iff.rfl

theorem nil_mem_alphabetStar (U : Finset α) : ([] : List α) ∈ alphabetStar U :=
  fun _ ha ↦ False.elim (List.not_mem_nil ha)

theorem append_mem_alphabetStar {U : Finset α} {u v : List α} :
    u ++ v ∈ alphabetStar U ↔ u ∈ alphabetStar U ∧ v ∈ alphabetStar U := by
  simp only [mem_alphabetStar, List.mem_append]
  constructor
  · intro h
    exact ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩
  · rintro ⟨hu, hv⟩ a (ha | ha)
    · exact hu a ha
    · exact hv a ha

theorem alphabetStar_mono {U V : Finset α} (hUV : U ⊆ V) :
    alphabetStar U ≤ alphabetStar V :=
  fun _ hw a ha ↦ hUV (hw a ha)

theorem overAlphabet_mono {U V : Finset α} {L : Language α}
    (hUV : U ⊆ V) (hL : OverAlphabet U L) : OverAlphabet V L :=
  fun w hw ↦ alphabetStar_mono hUV (hL w hw)

theorem overAlphabet_inter {U V : Finset α} {L : Language α} [DecidableEq α]
    (hU : OverAlphabet U L) (hV : OverAlphabet V L) : OverAlphabet (U ∩ V) L :=
  fun w hw a ha ↦ Finset.mem_inter.mpr ⟨hU w hw a ha, hV w hw a ha⟩

@[simp]
theorem wordPow_zero (w : List α) : wordPow w 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_succ (w : List α) (n : ℕ) : wordPow w (n + 1) = w ++ wordPow w n := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_one (w : List α) : wordPow w 1 = w := by
  simp [wordPow]

theorem wordPow_add (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

theorem wordPow_succ_right (w : List α) (n : ℕ) :
    wordPow w (n + 1) = wordPow w n ++ w := by
  simpa [wordPow_one] using wordPow_add w n 1

@[simp]
theorem wordPow_nil (n : ℕ) : wordPow ([] : List α) n = [] := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem length_wordPow (w : List α) (n : ℕ) : (wordPow w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_singleton (a : α) (n : ℕ) : wordPow [a] n = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem mem_wordPow_iff {w : List α} {n : ℕ} {a : α} :
    a ∈ wordPow w n ↔ n ≠ 0 ∧ a ∈ w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [wordPow_succ, List.mem_append, ih, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, true_and]
    constructor
    · rintro (h | ⟨_, h⟩) <;> exact h
    · exact Or.inl

theorem wordPow_mem_alphabetStar {U : Finset α} {w : List α} (hw : w ∈ alphabetStar U) (n : ℕ) :
    wordPow w n ∈ alphabetStar U := by
  intro a ha
  exact hw a (mem_wordPow_iff.mp ha).2

theorem isRegular_alphabetStar (U : Finset α) : (alphabetStar U).IsRegular := by
  classical
  have h : alphabetStar U = (⨆ a : ↑U, ({[a.1]} : Language α))∗ := by
    ext w
    simp only [mem_alphabetStar, Language.mem_kstar, Language.mem_iSup]
    constructor
    · intro hw
      refine ⟨w.map (fun a ↦ [a]), ?_, ?_⟩
      · clear hw
        induction w with
        | nil => rfl
        | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact ⟨⟨a, hw a ha⟩, Set.mem_singleton _⟩
    · rintro ⟨L, rfl, hL⟩ a ha
      obtain ⟨y, hyL, hay⟩ := List.mem_flatten.mp ha
      obtain ⟨c, hc⟩ := hL y hyL
      have hy : y = [c.1] := hc
      subst hy
      simp only [List.mem_singleton] at hay
      exact hay ▸ c.2
  rw [h]
  have hsup : (⨆ a : ↑U, ({[a.1]} : Language α)) =
      ⨆ a ∈ (Set.univ : Set ↑U), ({[a.1]} : Language α) := by
    ext w
    simp [Language.mem_iSup]
  rw [hsup]
  exact Cslib.Language.IsRegular.kstar
    (Cslib.Language.IsRegular.iSup (fun a _ ↦ Cslib.Language.IsRegular.char a.1))

theorem isRegular_singleton (w : List α) : ({w} : Language α).IsRegular := by
  induction w with
  | nil => exact Cslib.Language.IsRegular.one
  | cons a xs ih =>
    have hmul : ({a :: xs} : Language α) = ({[a]} : Language α) * ({xs} : Language α) := by
      ext u
      simp only [Language.mem_mul]
      constructor
      · intro hu
        have hu' : u = a :: xs := hu
        exact ⟨[a], rfl, xs, rfl, hu'.symm⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = [a] := hx
        have hy' : y = xs := hy
        subst hx' hy'
        rfl
    rw [hmul]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih

theorem isRegular_of_finite {L : Language α} (hL : (L : Set (List α)).Finite) : L.IsRegular := by
  classical
  have _ : Finite {w : List α // w ∈ L} := hL.to_subtype
  have hEq : L = ⨆ w ∈ (Set.univ : Set {w : List α // w ∈ L}), ({w.1} : Language α) := by
    ext u
    simp only [Language.mem_iSup, Set.mem_univ, iSup_pos]
    constructor
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨w, hw⟩
      have hu : u = w.1 := hw
      exact hu ▸ w.2
  rw [hEq]
  exact Cslib.Language.IsRegular.iSup (fun w _ ↦ isRegular_singleton w.1)

/-! ## Subregular Language Families (Section 2.1.1) -/

/-- A regular expression is union-free if it is built without the `+` (union) constructor. -/
def IsUnionFreeExpr : RegularExpression α → Prop
  | .zero => True
  | .epsilon => True
  | .char _ => True
  | .plus _ _ => False
  | .comp r s => IsUnionFreeExpr r ∧ IsUnionFreeExpr s
  | .star r => IsUnionFreeExpr r

/-- The language `[B, I, E, F]` of order `k` defined in `main.tex:245-248, 276-278`:
words shorter than `k` belong to `F`, and words `a₁ … aₙ` of length `n ≥ k` satisfy
`a₁ … aₖ ∈ B`, every proper infix `a_{j+1} … a_{j+k} ∈ I` for `1 ≤ j ≤ n - k - 1`,
and `a_{n-k+1} … aₙ ∈ E`. -/
def sltLanguage (k : ℕ) (B I E F : Set (List α)) : Language α :=
  {w : List α |
    if w.length < k then
      w ∈ F
    else
      w.take k ∈ B ∧
      (∀ j : ℕ, 1 ≤ j → j + k < w.length → (w.drop j).take k ∈ I) ∧
      w.drop (w.length - k) ∈ E}

theorem mem_sltLanguage_of_lt {k : ℕ} {B I E F : Set (List α)} {w : List α} (hw : w.length < k) :
    w ∈ sltLanguage k B I E F ↔ w ∈ F := by
  change (if w.length < k then w ∈ F else _) ↔ w ∈ F
  simp [hw]

theorem mem_sltLanguage_of_ge {k : ℕ} {B I E F : Set (List α)} {w : List α} (hw : k ≤ w.length) :
    w ∈ sltLanguage k B I E F ↔
      w.take k ∈ B ∧
      (∀ j : ℕ, 1 ≤ j → j + k < w.length → (w.drop j).take k ∈ I) ∧
      w.drop (w.length - k) ∈ E := by
  change (if w.length < k then w ∈ F else _) ↔ _
  simp [Nat.not_lt.mpr hw]

/-- `L` is finite with respect to alphabet `U`. -/
def IsFiniteOn (U : Finset α) (L : Language α) : Prop :=
  OverAlphabet U L ∧ (L : Set (List α)).Finite

/-- `L` is monoidal with respect to nonempty finite alphabet `U`: `L = U*` (`U.Nonempty`). -/
def IsMonoidalOn (U : Finset α) (L : Language α) : Prop :=
  U.Nonempty ∧ L = alphabetStar U

/-- `L` is nilpotent with respect to alphabet `U`: `L` or `U* \ L` is finite. -/
def IsNilpotentOn (U : Finset α) (L : Language α) : Prop :=
  OverAlphabet U L ∧ ((L : Set (List α)).Finite ∨ ((alphabetStar U : Set (List α)) \ L).Finite)

/-- `L` is combinational with respect to alphabet `U`: `L = U* X` for some `X ⊆ U`. -/
def IsCombinationalOn (U : Finset α) (L : Language α) : Prop :=
  ∃ X : Finset α, X ⊆ U ∧ L = {w : List α | ∃ u ∈ alphabetStar U, ∃ a ∈ X, w = u ++ [a]}

/-- `L` is definite with respect to alphabet `U`: `L = A ∪ U* B` for finite `A, B ⊆ U*`. -/
def IsDefiniteOn (U : Finset α) (L : Language α) : Prop :=
  ∃ A B : Finset (List α),
    (∀ w ∈ A, w ∈ alphabetStar U) ∧
    (∀ w ∈ B, w ∈ alphabetStar U) ∧
    L = (A : Set (List α)) ∪ {w : List α | ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b}

/-- `L` is regular with respect to alphabet `U`. -/
def IsRegularOn (U : Finset α) (L : Language α) : Prop :=
  OverAlphabet U L ∧ L.IsRegular

/-- `L` is regular suffix-closed with respect to alphabet `U`. -/
def IsSuffixClosedOn (U : Finset α) (L : Language α) : Prop :=
  IsRegularOn U L ∧ ∀ x y : List α, x ++ y ∈ L → y ∈ L

/-- `L` is ordered with respect to alphabet `U`: accepted by a finite DFA over `U`
whose state set is linearly ordered with monotone transitions (`main.tex:220-225`). -/
def IsOrderedOn (U : Finset α) (L : Language α) : Prop :=
  OverAlphabet U L ∧
  ∃ (σ : Type) (_ : Fintype σ) (_ : LinearOrder σ) (M : DFA (↑U) σ),
    (∀ a : ↑U, Monotone (fun s ↦ M.step s a)) ∧
    L = Language.map Subtype.val M.accepts

/-- `L` is regular commutative with respect to alphabet `U`. -/
def IsCommutativeOn (U : Finset α) (L : Language α) : Prop :=
  IsRegularOn U L ∧ ∀ w₁ w₂ : List α, w₁.Perm w₂ → w₁ ∈ L → w₂ ∈ L

/-- `L` is regular circular with respect to alphabet `U`. -/
def IsCircularOn (U : Finset α) (L : Language α) : Prop :=
  IsRegularOn U L ∧ ∀ u v : List α, u ++ v ∈ L → v ++ u ∈ L

/-- `L` is regular non-counting (star-free) with respect to alphabet `U`. -/
def IsNonCountingOn (U : Finset α) (L : Language α) : Prop :=
  IsRegularOn U L ∧
  ∃ k : ℕ, 1 ≤ k ∧
    ∀ x y z : List α,
      x ++ wordPow y k ++ z ∈ L ↔ x ++ wordPow y (k + 1) ++ z ∈ L

/-- `L` is regular power-separating with respect to alphabet `U`. -/
def IsPowerSeparatingOn (U : Finset α) (L : Language α) : Prop :=
  IsRegularOn U L ∧
  ∃ m : ℕ, 1 ≤ m ∧
    ∀ x : List α,
      (∀ n : ℕ, m ≤ n → wordPow x n ∉ L) ∨ (∀ n : ℕ, m ≤ n → wordPow x n ∈ L)

/-- `L` is union-free with respect to alphabet `U`. -/
def IsUnionFreeOn (U : Finset α) (L : Language α) : Prop :=
  OverAlphabet U L ∧
  ∃ r : RegularExpression (↑U), IsUnionFreeExpr r ∧ L = Language.map Subtype.val r.matches'

/-- `L` is strictly locally `k`-testable with respect to alphabet `U` (`k ≥ 1`). -/
def IsSLTOn (k : ℕ) (U : Finset α) (L : Language α) : Prop :=
  1 ≤ k ∧
  OverAlphabet U L ∧
  ∃ B I E F : Finset (List α),
    (∀ w ∈ B, w ∈ alphabetStar U ∧ w.length = k) ∧
    (∀ w ∈ I, w ∈ alphabetStar U ∧ w.length = k) ∧
    (∀ w ∈ E, w ∈ alphabetStar U ∧ w.length = k) ∧
    (∀ w ∈ F, w ∈ alphabetStar U ∧ w.length < k) ∧
    L = sltLanguage k (B : Set (List α)) (I : Set (List α))
          (E : Set (List α)) (F : Set (List α))

/-- `L` is strictly locally testable with respect to alphabet `U`. -/
def IsSLTAllOn (U : Finset α) (L : Language α) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsSLTOn k U L

/-- Language class associated with an alphabet-indexed family predicate `F`. -/
def familyClass (F : Finset α → Language α → Prop) : Set (Language α) :=
  {L : Language α | ∃ U : Finset α, F U L}

/-- The family `FIN` of finite languages. -/
def FIN : Set (Language α) := familyClass IsFiniteOn

/-- The family `MON` of monoidal languages. -/
def MON : Set (Language α) := familyClass IsMonoidalOn

/-- The family `NIL` of nilpotent languages. -/
def NIL : Set (Language α) := familyClass IsNilpotentOn

/-- The family `COMB` of combinational languages. -/
def COMB : Set (Language α) := familyClass IsCombinationalOn

/-- The family `DEF` of definite languages. -/
def DEF : Set (Language α) := familyClass IsDefiniteOn

/-- The family `SUF` of regular suffix-closed languages. -/
def SUF : Set (Language α) := familyClass IsSuffixClosedOn

/-- The family `ORD` of ordered languages. -/
def ORD : Set (Language α) := familyClass IsOrderedOn

/-- The family `COMM` of regular commutative languages. -/
def COMM : Set (Language α) := familyClass IsCommutativeOn

/-- The family `CIRC` of regular circular languages. -/
def CIRC : Set (Language α) := familyClass IsCircularOn

/-- The family `NC` of regular non-counting languages. -/
def NC : Set (Language α) := familyClass IsNonCountingOn

/-- The family `PS` of regular power-separating languages. -/
def PS : Set (Language α) := familyClass IsPowerSeparatingOn

/-- The family `UF` of union-free languages. -/
def UF : Set (Language α) := familyClass IsUnionFreeOn

/-- The family `SLT_k` of strictly locally `k`-testable languages. -/
def SLT (k : ℕ) : Set (Language α) := familyClass (IsSLTOn k)

/-- The family `SLT` of strictly locally testable languages. -/
def SLTAll : Set (Language α) := familyClass IsSLTAllOn

/-- The family `REG` of regular languages over finite alphabets. -/
def REG : Set (Language α) := familyClass IsRegularOn

theorem isCombinationalOn_overAlphabet {U : Finset α} {L : Language α}
    (h : IsCombinationalOn U L) : OverAlphabet U L := by
  rcases h with ⟨X, hXU, rfl⟩
  rintro w ⟨u, hu, a, ha, rfl⟩
  rw [append_mem_alphabetStar]
  exact ⟨hu, fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ hXU ha⟩

theorem isDefiniteOn_overAlphabet {U : Finset α} {L : Language α}
    (h : IsDefiniteOn U L) : OverAlphabet U L := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  rintro w (hw | ⟨u, hu, b, hb, rfl⟩)
  · exact hA w hw
  · exact append_mem_alphabetStar.mpr ⟨hu, hB b hb⟩

theorem isMonoidalOn_overAlphabet {U : Finset α} {L : Language α}
    (h : IsMonoidalOn U L) : OverAlphabet U L := by
  rw [h.2]
  exact fun _ hw ↦ hw

/-! ## Alphabet Restriction Equivalence for All 15 Families -/

private def restrictUFExpr {U V : Finset α} [DecidableEq α] :
    RegularExpression (↑U) → RegularExpression (↑(U ∩ V))
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a =>
    if h : a.1 ∈ V then .char ⟨a.1, Finset.mem_inter.mpr ⟨a.2, h⟩⟩ else .zero
  | .plus r s => .plus (restrictUFExpr r) (restrictUFExpr s)
  | .comp r s => .comp (restrictUFExpr r) (restrictUFExpr s)
  | .star r => .star (restrictUFExpr r)

private theorem isUnionFreeExpr_restrictUFExpr {U V : Finset α} [DecidableEq α]
    {r : RegularExpression (↑U)} (hr : IsUnionFreeExpr r) :
    IsUnionFreeExpr (restrictUFExpr (V := V) r) := by
  induction r with
  | zero => trivial
  | epsilon => trivial
  | char a =>
    simp only [restrictUFExpr]
    split_ifs <;> trivial
  | plus _ _ _ _ => exact False.elim hr
  | comp r s ihr ihs => exact ⟨ihr hr.1, ihs hr.2⟩
  | star r ihr => exact ihr hr

private theorem mem_map_matches'_restrictUFExpr {U V : Finset α} [DecidableEq α]
    (r : RegularExpression (↑U)) (w : List α) :
    w ∈ Language.map Subtype.val (restrictUFExpr (V := V) r).matches' ↔
      w ∈ Language.map Subtype.val r.matches' ∧ w ∈ alphabetStar V := by
  induction r generalizing w with
  | zero =>
    change w ∈ Language.map Subtype.val (0 : RegularExpression _).matches' ↔
      w ∈ Language.map Subtype.val (0 : RegularExpression _).matches' ∧ w ∈ alphabetStar V
    simp
  | epsilon =>
    change w ∈ Language.map Subtype.val (1 : RegularExpression _).matches' ↔
      w ∈ Language.map Subtype.val (1 : RegularExpression _).matches' ∧ w ∈ alphabetStar V
    simp only [RegularExpression.matches'_epsilon, map_one, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨rfl, nil_mem_alphabetStar V⟩
    · rintro ⟨rfl, _⟩; rfl
  | char a =>
    simp only [restrictUFExpr]
    by_cases ha : a.1 ∈ V
    · simp only [ha, ↓reduceDIte, RegularExpression.matches'_char]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : u = [⟨a.1, Finset.mem_inter.mpr ⟨a.2, ha⟩⟩] := hu
        subst hu'
        refine ⟨⟨[a], rfl, rfl⟩, fun c hc ↦ ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
        exact hc ▸ ha
      · rintro ⟨⟨u, hu, rfl⟩, _⟩
        have hu' : u = [a] := hu
        subst hu'
        exact ⟨[⟨a.1, Finset.mem_inter.mpr ⟨a.2, ha⟩⟩], rfl, rfl⟩
    · simp only [ha, ↓reduceDIte]
      change w ∈ Language.map Subtype.val (0 : RegularExpression _).matches' ↔ _
      rw [RegularExpression.matches'_zero, map_zero]
      constructor
      · intro hw
        exact False.elim hw
      · rintro ⟨⟨u, hu, rfl⟩, hwV⟩
        have hu' : u = [a] := hu
        subst hu'
        exact ha (hwV a.1 (by simp))
  | plus r s ihr ihs =>
    change w ∈ Language.map Subtype.val
        (restrictUFExpr (V := V) r + restrictUFExpr (V := V) s).matches' ↔
      w ∈ Language.map Subtype.val (r + s).matches' ∧ w ∈ alphabetStar V
    simp only [RegularExpression.matches'_add, map_add, Language.mem_add]
    rw [ihr w, ihs w]
    tauto
  | comp r s ihr ihs =>
    change w ∈ Language.map Subtype.val
        (restrictUFExpr (V := V) r * restrictUFExpr (V := V) s).matches' ↔
      w ∈ Language.map Subtype.val (r * s).matches' ∧ w ∈ alphabetStar V
    simp only [RegularExpression.matches'_mul, map_mul, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu' := (ihr u).mp hu
      have hv' := (ihs v).mp hv
      exact ⟨⟨u, hu'.1, v, hv'.1, rfl⟩, append_mem_alphabetStar.mpr ⟨hu'.2, hv'.2⟩⟩
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, hV⟩
      rw [append_mem_alphabetStar] at hV
      exact ⟨u, (ihr u).mpr ⟨hu, hV.1⟩, v, (ihs v).mpr ⟨hv, hV.2⟩, rfl⟩
  | star r ihr =>
    simp only [restrictUFExpr, RegularExpression.matches'_star, Language.map_kstar,
      Language.mem_kstar]
    constructor
    · rintro ⟨L, rfl, hL⟩
      refine ⟨⟨L, rfl, fun y hy ↦ ((ihr y).mp (hL y hy)).1⟩, ?_⟩
      intro a ha
      obtain ⟨y, hyL, hay⟩ := List.mem_flatten.mp ha
      exact ((ihr y).mp (hL y hyL)).2 a hay
    · rintro ⟨⟨L, rfl, hL⟩, hV⟩
      refine ⟨L, rfl, fun y hy ↦ (ihr y).mpr ⟨hL y hy, ?_⟩⟩
      intro a hay
      exact hV a (List.mem_flatten.mpr ⟨y, hy, hay⟩)

/-- A family predicate `F` is downward-compatible with ambient alphabets if any `L ⊆ V*`
that belongs to `F` over some finite alphabet `U` also belongs to `F` over some `U' ⊆ V`. -/
def AlphabetCompatible (F : Finset α → Language α → Prop) : Prop :=
  ∀ (V : Finset α) (L : Language α),
    (∃ U : Finset α, U ⊆ V ∧ F U L) ↔ (OverAlphabet V L ∧ L ∈ familyClass F)

theorem alphabetCompatible_of_restrict {F : Finset α → Language α → Prop}
    (hOver : ∀ U L, F U L → OverAlphabet U L)
    (hRestr : ∀ U V L, OverAlphabet V L → F U L → ∃ U', U' ⊆ V ∧ F U' L) :
    AlphabetCompatible F := by
  intro V L
  constructor
  · rintro ⟨U, hUV, hFU⟩
    exact ⟨overAlphabet_mono hUV (hOver U L hFU), U, hFU⟩
  · rintro ⟨hV, U, hFU⟩
    exact hRestr U V L hV hFU

theorem alphabetCompatible_fin : AlphabetCompatible (IsFiniteOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1) ?_
  intro U V L hV ⟨hU, hfin⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, overAlphabet_inter hU hV, hfin⟩

theorem alphabetCompatible_mon : AlphabetCompatible (IsMonoidalOn (α := α)) := by
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ isMonoidalOn_overAlphabet h) ?_
  intro U V L hV ⟨hUne, hU⟩
  have hUV : U ⊆ V := by
    intro a ha
    have hmem : [a] ∈ L := by
      rw [hU]
      intro c hc
      simp only [List.mem_singleton] at hc
      exact hc ▸ ha
    exact hV [a] hmem a (by simp)
  exact ⟨U, hUV, hUne, hU⟩

theorem alphabetCompatible_nil : AlphabetCompatible (IsNilpotentOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1) ?_
  intro U V L hV ⟨hU, hcases⟩
  rcases hcases with hfin | hcofin
  · exact ⟨U ∩ V, Finset.inter_subset_right, overAlphabet_inter hU hV, Or.inl hfin⟩
  · have hUV : U ⊆ V := by
      intro a ha
      have hInf : Set.Infinite (Set.range (fun n : ℕ ↦ List.replicate (n + 1) a)) := by
        apply Set.infinite_range_of_injective
        intro m n hmn
        have hlen := congrArg List.length hmn
        simp only [List.length_replicate, Nat.add_right_cancel_iff] at hlen
        exact hlen
      have hNotSub : ¬ (Set.range (fun n : ℕ ↦ List.replicate (n + 1) a) ⊆
          (alphabetStar U : Set (List α)) \ L) :=
        fun hsub ↦ hInf (hcofin.subset hsub)
      rw [Set.not_subset] at hNotSub
      obtain ⟨w, ⟨n, rfl⟩, hw⟩ := hNotSub
      have hwU : List.replicate (n + 1) a ∈ alphabetStar U := by
        intro c hc
        rw [List.mem_replicate] at hc
        exact hc.2 ▸ ha
      have hwL : List.replicate (n + 1) a ∈ L := by
        by_contra hnotL
        exact hw ⟨hwU, hnotL⟩
      exact hV _ hwL a (List.mem_replicate.mpr ⟨Nat.succ_ne_zero n, rfl⟩)
    exact ⟨U, hUV, hU, Or.inr hcofin⟩

theorem alphabetCompatible_comb : AlphabetCompatible (IsCombinationalOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ isCombinationalOn_overAlphabet h) ?_
  intro U V L hV hComb
  rcases hComb with ⟨X, hXU, rfl⟩
  by_cases hX : X = ∅
  · subst hX
    refine ⟨∅, Finset.empty_subset V, ∅, Finset.Subset.refl _, ?_⟩
    ext w
    simp
  · obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hX
    have hUV : U ⊆ V := by
      intro a ha
      have haU : [a] ∈ alphabetStar U := fun c hc ↦ by
        simp only [List.mem_singleton] at hc
        exact hc ▸ ha
      have hmem : [a, x] ∈
          ({w : List α | ∃ u ∈ alphabetStar U, ∃ c ∈ X, w = u ++ [c]} : Language α) :=
        ⟨[a], haU, x, hxX, rfl⟩
      exact hV [a, x] hmem a (by simp)
    exact ⟨U, hUV, X, hXU, rfl⟩

theorem alphabetCompatible_def : AlphabetCompatible (IsDefiniteOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ isDefiniteOn_overAlphabet h) ?_
  intro U V L hV hDef
  rcases hDef with ⟨A, B, hA, hB, rfl⟩
  by_cases hBne : B = ∅
  · subst hBne
    refine ⟨U ∩ V, Finset.inter_subset_right, A, ∅, ?_, by simp, ?_⟩
    · intro w hw
      exact overAlphabet_inter (fun x hx ↦ by
        rcases hx with hxA | ⟨_, _, b, hb, _⟩
        · exact hA x hxA
        · exact False.elim (Finset.notMem_empty b hb)) hV w (Or.inl hw)
    · ext w
      simp
  · obtain ⟨b, hbB⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
    have hUV : U ⊆ V := by
      intro a ha
      have haU : [a] ∈ alphabetStar U := fun c hc ↦ by
        simp only [List.mem_singleton] at hc
        exact hc ▸ ha
      have hmem : a :: b ∈ ((((A : Set (List α)) ∪
          {w : List α | ∃ u ∈ alphabetStar U, ∃ c ∈ B, w = u ++ c}) : Set (List α)) : Language α) :=
        Or.inr ⟨[a], haU, b, hbB, rfl⟩
      exact hV (a :: b) hmem a (by simp)
    exact ⟨U, hUV, A, B, hA, hB, rfl⟩

theorem alphabetCompatible_reg : AlphabetCompatible (IsRegularOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1) ?_
  intro U V L hV ⟨hU, hreg⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, overAlphabet_inter hU hV, hreg⟩

theorem alphabetCompatible_suf : AlphabetCompatible (IsSuffixClosedOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1.1) ?_
  intro U V L hV ⟨⟨hU, hreg⟩, hsuf⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, ⟨overAlphabet_inter hU hV, hreg⟩, hsuf⟩

theorem alphabetCompatible_ord : AlphabetCompatible (IsOrderedOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1) ?_
  intro U V L hV ⟨hU, σ, hfin, hlin, M, hmono, hL⟩
  let incl : ↑(U ∩ V) → ↑U := fun a ↦ ⟨a.1, (Finset.mem_inter.mp a.2).1⟩
  let M' : DFA (↑(U ∩ V)) σ := M.comap incl
  have hfold : ∀ (s : σ) (l : List ↑(U ∩ V)),
      M'.evalFrom s l = M.evalFrom s (l.map incl) := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons x xs ih => exact ih (M.step s (incl x))
  refine ⟨U ∩ V, Finset.inter_subset_right, overAlphabet_inter hU hV,
    σ, hfin, hlin, M', fun a ↦ hmono (incl a), ?_⟩
  ext w
  constructor
  · intro hw
    have hwM : w ∈ Language.map Subtype.val M.accepts := hL ▸ hw
    rcases hwM with ⟨u, hu, rfl⟩
    let u' : List ↑(U ∩ V) := u.pmap (fun a ha ↦ ⟨a.1, Finset.mem_inter.mpr ⟨a.2, ha⟩⟩)
      (fun a ha ↦ hV _ hw a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩))
    have hmap : u'.map incl = u := by
      have haux : ∀ (l : List ↑U) (hl : ∀ a ∈ l, a.1 ∈ V),
          (l.pmap (fun a ha ↦ (⟨a.1, Finset.mem_inter.mpr ⟨a.2, ha⟩⟩ : ↑(U ∩ V))) hl).map incl =
            l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.map_cons, List.cons.injEq]
          exact ⟨rfl, ih (fun a ha ↦ hl a (List.mem_cons_of_mem x ha))⟩
      exact haux u _
    refine ⟨u', ?_, ?_⟩
    · change M'.evalFrom M.start u' ∈ M.accept
      rw [hfold M.start u', hmap]
      exact hu
    · have hval : ∀ (x : ↑(U ∩ V)), x.1 = (incl x).1 := fun _ ↦ rfl
      calc
        u'.map Subtype.val = (u'.map incl).map Subtype.val := by
          rw [List.map_map]
          rfl
        _ = u.map Subtype.val := by rw [hmap]
  · rintro ⟨u', hu', rfl⟩
    rw [hL]
    refine ⟨u'.map incl, ?_, by simp [incl]⟩
    change M.evalFrom M.start (u'.map incl) ∈ M.accept
    rw [← hfold M.start u']
    exact hu'

theorem alphabetCompatible_comm : AlphabetCompatible (IsCommutativeOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1.1) ?_
  intro U V L hV ⟨⟨hU, hreg⟩, hcomm⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, ⟨overAlphabet_inter hU hV, hreg⟩, hcomm⟩

theorem alphabetCompatible_circ : AlphabetCompatible (IsCircularOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1.1) ?_
  intro U V L hV ⟨⟨hU, hreg⟩, hcirc⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, ⟨overAlphabet_inter hU hV, hreg⟩, hcirc⟩

theorem alphabetCompatible_nc : AlphabetCompatible (IsNonCountingOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1.1) ?_
  intro U V L hV ⟨⟨hU, hreg⟩, hnc⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, ⟨overAlphabet_inter hU hV, hreg⟩, hnc⟩

theorem alphabetCompatible_ps : AlphabetCompatible (IsPowerSeparatingOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1.1) ?_
  intro U V L hV ⟨⟨hU, hreg⟩, hps⟩
  exact ⟨U ∩ V, Finset.inter_subset_right, ⟨overAlphabet_inter hU hV, hreg⟩, hps⟩

theorem alphabetCompatible_uf : AlphabetCompatible (IsUnionFreeOn (α := α)) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.1) ?_
  intro U V L hV ⟨hU, r, huf, hL⟩
  refine ⟨U ∩ V, Finset.inter_subset_right, overAlphabet_inter hU hV,
    restrictUFExpr (V := V) r, isUnionFreeExpr_restrictUFExpr huf, ?_⟩
  ext w
  rw [mem_map_matches'_restrictUFExpr, ← hL]
  exact ⟨fun hw ↦ ⟨hw, hV w hw⟩, fun hw ↦ hw.1⟩

theorem alphabetCompatible_slt (k : ℕ) : AlphabetCompatible (IsSLTOn (α := α) k) := by
  classical
  refine alphabetCompatible_of_restrict (fun _ _ h ↦ h.2.1) ?_
  intro U V L hV ⟨hk, hU, B, I, E, F, hB, hI, hE, hF, hL⟩
  let filt := fun S : Finset (List α) ↦ S.filter (fun w ↦ ∀ a ∈ w, a ∈ U ∩ V)
  refine ⟨U ∩ V, Finset.inter_subset_right, hk, overAlphabet_inter hU hV,
    filt B, filt I, filt E, filt F, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [filt, Finset.mem_filter] at hw
    exact ⟨hw.2, (hB w hw.1).2⟩
  · intro w hw
    simp only [filt, Finset.mem_filter] at hw
    exact ⟨hw.2, (hI w hw.1).2⟩
  · intro w hw
    simp only [filt, Finset.mem_filter] at hw
    exact ⟨hw.2, (hE w hw.1).2⟩
  · intro w hw
    simp only [filt, Finset.mem_filter] at hw
    exact ⟨hw.2, (hF w hw.1).2⟩
  · ext w
    by_cases hlen : w.length < k
    · rw [mem_sltLanguage_of_lt hlen]
      constructor
      · intro hw
        have hwF : w ∈ F := (mem_sltLanguage_of_lt hlen).mp (hL ▸ hw)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hwF, overAlphabet_inter hU hV w hw⟩)
      · intro hw
        simp only [filt, Finset.mem_coe, Finset.mem_filter] at hw
        rw [hL]
        exact (mem_sltLanguage_of_lt hlen).mpr hw.1
    · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      constructor
      · intro hw
        have hwUV : ∀ a ∈ w, a ∈ U ∩ V := overAlphabet_inter hU hV w hw
        have hw' := (mem_sltLanguage_of_ge hge).mp (hL ▸ hw)
        refine ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hw'.1,
            fun a ha ↦ hwUV a (List.mem_of_mem_take ha)⟩), ?_, ?_⟩
        · intro j hj1 hj2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hw'.2.1 j hj1 hj2,
            fun a ha ↦ hwUV a (List.mem_of_mem_drop (List.mem_of_mem_take ha))⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hw'.2.2,
            fun a ha ↦ hwUV a (List.mem_of_mem_drop ha)⟩)
      · rintro ⟨hBw, hIw, hEw⟩
        simp only [filt, Finset.mem_coe, Finset.mem_filter] at hBw hEw
        rw [hL, mem_sltLanguage_of_ge hge]
        refine ⟨hBw.1, fun j hj1 hj2 ↦ ?_, hEw.1⟩
        have := hIw j hj1 hj2
        simp only [filt, Finset.mem_coe, Finset.mem_filter] at this
        exact this.1

theorem alphabetCompatible_sltAll : AlphabetCompatible (IsSLTAllOn (α := α)) := by
  refine alphabetCompatible_of_restrict (fun _ _ ⟨_, _, h⟩ ↦ h.2.1) ?_
  intro U V L hV ⟨k, hk, hSLT⟩
  obtain ⟨U', hU'V, hSLT'⟩ :=
    (alphabetCompatible_slt k V L).mpr ⟨hV, U, hSLT⟩
  exact ⟨U', hU'V, k, hk, hSLT'⟩

/-! ## Contextual Grammars and Derivation Modes (Section 2.2) -/

/-- A selection pair `(S, C)` consisting of a selection language `S` and a finite list `C`
of contexts `(u, v)`. -/
@[ext]
structure SelectionPair (α : Type*) where
  /-- The selection language `S`. -/
  selection : Language α
  /-- The finite collection `C` of contexts `(u, v)`. -/
  contexts : List (List α × List α)

/-- A contextual grammar `G = (V, P, A)` with basic alphabet `V`, finite list of selection
pairs `P`, and finite list of axioms `A` (`main.tex:580-595`). -/
@[ext]
structure ContextualGrammar (α : Type*) where
  /-- The basic alphabet `V`. -/
  alphabet : Finset α
  /-- The finite collection `P` of selection pairs `(S, C)`. -/
  rules : List (SelectionPair α)
  /-- The finite collection `A` of axioms. -/
  axioms : List (List α)

/-- Validity of `G` with respect to an alphabet-indexed selection family `F`:
all axioms and contexts lie over `G.alphabet`, and every selection language belongs to `F`
with respect to some subalphabet `U ⊆ G.alphabet` (`main.tex:586-591`). -/
def ValidGrammarOn (F : Finset α → Language α → Prop) (G : ContextualGrammar α) : Prop :=
  (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
  (∀ p ∈ G.rules,
    (∃ U : Finset α, U ⊆ G.alphabet ∧ F U p.selection) ∧
    (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet))

/-- Validity of `G` with respect to a language class `X`:
all axioms, contexts, and selection languages lie over `G.alphabet` and every selection
language belongs to `X`. -/
def ValidGrammar (X : Set (Language α)) (G : ContextualGrammar α) : Prop :=
  (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
  (∀ p ∈ G.rules,
    OverAlphabet G.alphabet p.selection ∧ p.selection ∈ X ∧
    (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet))

/-- Validity of `G` when every selection language is required to belong to `F` with respect to
the full basic alphabet `G.alphabet` (used for the sharp repair of Lemma `l-ic-32`). -/
def ValidGrammarFull (F : Finset α → Language α → Prop) (G : ContextualGrammar α) : Prop :=
  (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
  (∀ p ∈ G.rules,
    F G.alphabet p.selection ∧
    (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet))

theorem validGrammarOn_iff_validGrammar {F : Finset α → Language α → Prop}
    (hCompat : AlphabetCompatible F) (G : ContextualGrammar α) :
    ValidGrammarOn F G ↔ ValidGrammar (familyClass F) G := by
  constructor
  · rintro ⟨hAx, hRules⟩
    refine ⟨hAx, fun p hp ↦ ?_⟩
    obtain ⟨hSel, hCtx⟩ := hRules p hp
    have ⟨hOver, hMem⟩ := (hCompat G.alphabet p.selection).mp hSel
    exact ⟨hOver, hMem, hCtx⟩
  · rintro ⟨hAx, hRules⟩
    refine ⟨hAx, fun p hp ↦ ?_⟩
    obtain ⟨hOver, hMem, hCtx⟩ := hRules p hp
    exact ⟨(hCompat G.alphabet p.selection).mpr ⟨hOver, hMem⟩, hCtx⟩

/-- One external derivation step `x ⇒_ex y`: `x ∈ S` and `y = u x v` for some `(S, C) ∈ G.rules`
and `(u, v) ∈ C` (`main.tex:600-604`). -/
def ExtStep (G : ContextualGrammar α) (x y : List α) : Prop :=
  ∃ p ∈ G.rules, x ∈ p.selection ∧ ∃ c ∈ p.contexts, y = c.1 ++ x ++ c.2

/-- Reflexive-transitive closure `⇒*_ex` of external derivation (`main.tex:611-612`). -/
def ExtDerives (G : ContextualGrammar α) : List α → List α → Prop :=
  Relation.ReflTransGen (ExtStep G)

/-- One internal derivation step `x ⇒_in y`: `x = x₁ x₂ x₃`, `x₂ ∈ S`, and `y = x₁ u x₂ v x₃`
for some `(S, C) ∈ G.rules` and `(u, v) ∈ C` (`main.tex:605-609`). -/
def IntStep (G : ContextualGrammar α) (x y : List α) : Prop :=
  ∃ x₁ x₂ x₃ : List α, x = x₁ ++ x₂ ++ x₃ ∧
    ∃ p ∈ G.rules, x₂ ∈ p.selection ∧ ∃ c ∈ p.contexts,
      y = x₁ ++ c.1 ++ x₂ ++ c.2 ++ x₃

/-- Reflexive-transitive closure `⇒*_in` of internal derivation (`main.tex:611-612`). -/
def IntDerives (G : ContextualGrammar α) : List α → List α → Prop :=
  Relation.ReflTransGen (IntStep G)

/-- The language `L_ex(G)` generated externally by `G` (`main.tex:613-615`). -/
def extLanguage (G : ContextualGrammar α) : Language α :=
  {z : List α | ∃ x ∈ G.axioms, ExtDerives G x z}

/-- The language `L_in(G)` generated internally by `G` (`main.tex:613-615`). -/
def intLanguage (G : ContextualGrammar α) : Language α :=
  {z : List α | ∃ x ∈ G.axioms, IntDerives G x z}

/-- The family `EC(X)` of languages externally generated by contextual grammars with selection
in `X` (`main.tex:617-619`). -/
def EC (X : Set (Language α)) : Set (Language α) :=
  {L : Language α | ∃ G : ContextualGrammar α, ValidGrammar X G ∧ extLanguage G = L}

/-- The family `IC(X)` of languages internally generated by contextual grammars with selection
in `X` (`main.tex:617-619`). -/
def IC (X : Set (Language α)) : Set (Language α) :=
  {L : Language α | ∃ G : ContextualGrammar α, ValidGrammar X G ∧ intLanguage G = L}

/-- Alphabet-indexed external family `EC_on(F)` matching `main.tex:586-591` literally. -/
def ECOn (F : Finset α → Language α → Prop) : Set (Language α) :=
  {L : Language α | ∃ G : ContextualGrammar α, ValidGrammarOn F G ∧ extLanguage G = L}

/-- Alphabet-indexed internal family `IC_on(F)` matching `main.tex:586-591` literally. -/
def ICOn (F : Finset α → Language α → Prop) : Set (Language α) :=
  {L : Language α | ∃ G : ContextualGrammar α, ValidGrammarOn F G ∧ intLanguage G = L}

/-- Full-alphabet internal family `IC_full(F)` where every selection language must belong to `F`
with respect to `G.alphabet` itself. -/
def ICFull (F : Finset α → Language α → Prop) : Set (Language α) :=
  {L : Language α | ∃ G : ContextualGrammar α, ValidGrammarFull F G ∧ intLanguage G = L}

theorem ecOn_eq_ec {F : Finset α → Language α → Prop} (hCompat : AlphabetCompatible F) :
    ECOn F = EC (familyClass F) := by
  ext L
  simp only [ECOn, EC, Set.mem_ofPred_eq, validGrammarOn_iff_validGrammar hCompat]

theorem icOn_eq_ic {F : Finset α → Language α → Prop} (hCompat : AlphabetCompatible F) :
    ICOn F = IC (familyClass F) := by
  ext L
  simp only [ICOn, IC, Set.mem_ofPred_eq, validGrammarOn_iff_validGrammar hCompat]

/-- **Lemma 2.8 (`l-context-gramm-monoton`, `main.tex:624-628`)**:
Monotonicity of `EC` and `IC` with respect to selection language classes. -/
theorem lemma_context_gramm_monoton {X Y : Set (Language α)} (hXY : X ⊆ Y) :
    EC X ⊆ EC Y ∧ IC X ⊆ IC Y := by
  constructor
  · rintro L ⟨G, ⟨hAx, hRules⟩, hL⟩
    exact ⟨G, ⟨hAx, fun p hp ↦
      let ⟨hOver, hMem, hCtx⟩ := hRules p hp
      ⟨hOver, hXY hMem, hCtx⟩⟩, hL⟩
  · rintro L ⟨G, ⟨hAx, hRules⟩, hL⟩
    exact ⟨G, ⟨hAx, fun p hp ↦
      let ⟨hOver, hMem, hCtx⟩ := hRules p hp
      ⟨hOver, hXY hMem, hCtx⟩⟩, hL⟩

theorem ec_mono {X Y : Set (Language α)} (hXY : X ⊆ Y) : EC X ⊆ EC Y :=
  (lemma_context_gramm_monoton hXY).1

theorem ic_mono {X Y : Set (Language α)} (hXY : X ⊆ Y) : IC X ⊆ IC Y :=
  (lemma_context_gramm_monoton hXY).2

/-! ## Basic Derivation and Induction Helpers -/

theorem axiom_mem_extLanguage {G : ContextualGrammar α} {w : List α} (hw : w ∈ G.axioms) :
    w ∈ extLanguage G :=
  ⟨w, hw, Relation.ReflTransGen.refl⟩

theorem axiom_mem_intLanguage {G : ContextualGrammar α} {w : List α} (hw : w ∈ G.axioms) :
    w ∈ intLanguage G :=
  ⟨w, hw, Relation.ReflTransGen.refl⟩

theorem extStep_mem_extLanguage {G : ContextualGrammar α} {x y : List α}
    (hx : x ∈ extLanguage G) (hxy : ExtStep G x y) : y ∈ extLanguage G := by
  rcases hx with ⟨a, ha, hax⟩
  exact ⟨a, ha, hax.tail hxy⟩

theorem intStep_mem_intLanguage {G : ContextualGrammar α} {x y : List α}
    (hx : x ∈ intLanguage G) (hxy : IntStep G x y) : y ∈ intLanguage G := by
  rcases hx with ⟨a, ha, hax⟩
  exact ⟨a, ha, hax.tail hxy⟩

theorem extLanguage_induction {G : ContextualGrammar α} {P : List α → Prop}
    (hAx : ∀ w ∈ G.axioms, P w)
    (hStep : ∀ x y, x ∈ extLanguage G → P x → ExtStep G x y → P y) :
    ∀ w ∈ extLanguage G, P w := by
  rintro w ⟨a, ha, haw⟩
  induction haw with
  | refl => exact hAx a ha
  | @tail b c hab hbc ih => exact hStep b c ⟨a, ha, hab⟩ ih hbc

theorem intLanguage_induction {G : ContextualGrammar α} {P : List α → Prop}
    (hAx : ∀ w ∈ G.axioms, P w)
    (hStep : ∀ x y, x ∈ intLanguage G → P x → IntStep G x y → P y) :
    ∀ w ∈ intLanguage G, P w := by
  rintro w ⟨a, ha, haw⟩
  induction haw with
  | refl => exact hAx a ha
  | @tail b c hab hbc ih => exact hStep b c ⟨a, ha, hab⟩ ih hbc

theorem extStep_length_le {G : ContextualGrammar α} {x y : List α} (h : ExtStep G x y) :
    x.length ≤ y.length := by
  rcases h with ⟨_, _, _, c, _, rfl⟩
  simp only [List.length_append]
  omega

theorem intStep_length_le {G : ContextualGrammar α} {x y : List α} (h : IntStep G x y) :
    x.length ≤ y.length := by
  rcases h with ⟨x₁, x₂, x₃, rfl, _, _, _, c, _, rfl⟩
  simp only [List.length_append]
  omega

/-- If a word `y ∈ L_ex(G)` is strictly longer than every axiom of `G`, then it is derived
in a strictly length-increasing final step from some `x ∈ L_ex(G)`. -/
theorem exists_strict_extStep_of_gt_axioms {G : ContextualGrammar α} {y : List α}
    (hy : y ∈ extLanguage G) (hgt : ∀ a ∈ G.axioms, a.length < y.length) :
    ∃ x ∈ extLanguage G, ExtStep G x y ∧ x.length < y.length := by
  rcases hy with ⟨a, ha, hay⟩
  induction hay with
  | refl => exact False.elim (Nat.lt_irrefl _ (hgt a ha))
  | @tail b c hab hbc ih =>
    by_cases hlt : b.length < c.length
    · exact ⟨b, ⟨a, ha, hab⟩, hbc, hlt⟩
    · have hle := extStep_length_le hbc
      have heq : b.length = c.length := Nat.le_antisymm hle (Nat.le_of_not_lt hlt)
      rcases hbc with ⟨p, hp, hbS, ctx, hctx, hEq⟩
      have hc0 : ctx.1 = [] ∧ ctx.2 = [] := by
        have hlen : (ctx.1 ++ b ++ ctx.2).length = b.length := hEq ▸ heq.symm
        simp only [List.length_append] at hlen
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      have hbc_eq : c = b := by simpa [hc0.1, hc0.2] using hEq
      subst hbc_eq
      exact ih hgt

/-- If a word `y ∈ L_in(G)` is strictly longer than every axiom of `G`, then it is derived
in a strictly length-increasing final step from some `x ∈ L_in(G)`. -/
theorem exists_strict_intStep_of_gt_axioms {G : ContextualGrammar α} {y : List α}
    (hy : y ∈ intLanguage G) (hgt : ∀ a ∈ G.axioms, a.length < y.length) :
    ∃ x ∈ intLanguage G, IntStep G x y ∧ x.length < y.length := by
  rcases hy with ⟨a, ha, hay⟩
  induction hay with
  | refl => exact False.elim (Nat.lt_irrefl _ (hgt a ha))
  | @tail b c hab hbc ih =>
    by_cases hlt : b.length < c.length
    · exact ⟨b, ⟨a, ha, hab⟩, hbc, hlt⟩
    · have hle := intStep_length_le hbc
      have heq : b.length = c.length := Nat.le_antisymm hle (Nat.le_of_not_lt hlt)
      rcases hbc with ⟨x₁, x₂, x₃, hbEq, p, hp, hx2S, ctx, hctx, hcEq⟩
      have hc0 : ctx.1 = [] ∧ ctx.2 = [] := by
        have hlen : (x₁ ++ ctx.1 ++ x₂ ++ ctx.2 ++ x₃).length = (x₁ ++ x₂ ++ x₃).length := by
          rw [← hcEq, ← hbEq, heq]
        simp only [List.length_append] at hlen
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      have hbc_eq : c = b := by
        rw [hcEq, hbEq, hc0.1, hc0.2]
        simp
      subst hbc_eq
      exact ih hgt

/-- Upper bound on the lengths of all axioms and all context lengths in a contextual grammar. -/
def grammarMaxSize (G : ContextualGrammar α) : ℕ :=
  let maxAx := G.axioms.foldr (fun w m ↦ max w.length m) 0
  let maxCtx := G.rules.foldr
    (fun p m ↦ max (p.contexts.foldr (fun c k ↦ max (c.1.length + c.2.length) k) 0) m) 0
  max maxAx maxCtx

private theorem le_foldr_max {β : Type*} (f : β → ℕ) (l : List β) (x : β) (hx : x ∈ l) :
    f x ≤ l.foldr (fun y m ↦ max (f y) m) 0 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem axiom_length_le_grammarMaxSize {G : ContextualGrammar α} {a : List α} (ha : a ∈ G.axioms) :
    a.length ≤ grammarMaxSize G :=
  le_trans (le_foldr_max List.length G.axioms a ha) (le_max_left _ _)

theorem context_length_le_grammarMaxSize {G : ContextualGrammar α} {p : SelectionPair α}
    (hp : p ∈ G.rules) {c : List α × List α} (hc : c ∈ p.contexts) :
    c.1.length + c.2.length ≤ grammarMaxSize G := by
  have h1 : c.1.length + c.2.length ≤
      p.contexts.foldr (fun c k ↦ max (c.1.length + c.2.length) k) 0 :=
    le_foldr_max (fun c : List α × List α ↦ c.1.length + c.2.length) p.contexts c hc
  have h2 := le_foldr_max
    (fun q : SelectionPair α ↦ q.contexts.foldr (fun c k ↦ max (c.1.length + c.2.length) k) 0)
    G.rules p hp
  exact le_trans (le_trans h1 h2) (le_max_right _ _)

/-! ## Semantic Characterization Lemmas -/

theorem overAlphabet_iff {U : Finset α} {L : Language α} :
    OverAlphabet U L ↔ ∀ w ∈ L, w ∈ alphabetStar U :=
  Iff.rfl

theorem incomparable_iff {β : Type*} {X Y : Set β} :
    Incomparable X Y ↔ ¬ (X ⊆ Y) ∧ ¬ (Y ⊆ X) :=
  Iff.rfl

theorem isUnionFreeExpr_zero : IsUnionFreeExpr (RegularExpression.zero (α := α)) := trivial

theorem isUnionFreeExpr_epsilon : IsUnionFreeExpr (RegularExpression.epsilon (α := α)) := trivial

@[simp]
theorem isUnionFreeExpr_char (a : α) : IsUnionFreeExpr (RegularExpression.char a) := trivial

theorem isUnionFreeExpr_plus (r s : RegularExpression α) :
    IsUnionFreeExpr (RegularExpression.plus r s) ↔ False := Iff.rfl

theorem isUnionFreeExpr_comp_iff (r s : RegularExpression α) :
    IsUnionFreeExpr (RegularExpression.comp r s) ↔ IsUnionFreeExpr r ∧ IsUnionFreeExpr s :=
  Iff.rfl

@[simp]
theorem isUnionFreeExpr_star (r : RegularExpression α) :
    IsUnionFreeExpr (RegularExpression.star r) ↔ IsUnionFreeExpr r := Iff.rfl

theorem isFiniteOn_iff {U : Finset α} {L : Language α} :
    IsFiniteOn U L ↔ OverAlphabet U L ∧ (L : Set (List α)).Finite := Iff.rfl

theorem isMonoidalOn_iff {U : Finset α} {L : Language α} :
    IsMonoidalOn U L ↔ U.Nonempty ∧ L = alphabetStar U := Iff.rfl

theorem isNilpotentOn_iff {U : Finset α} {L : Language α} :
    IsNilpotentOn U L ↔
      OverAlphabet U L ∧
      ((L : Set (List α)).Finite ∨ ((alphabetStar U : Set (List α)) \ L).Finite) :=
  Iff.rfl

theorem isCombinationalOn_iff {U : Finset α} {L : Language α} :
    IsCombinationalOn U L ↔
      ∃ X : Finset α, X ⊆ U ∧ L = {w : List α | ∃ u ∈ alphabetStar U, ∃ a ∈ X, w = u ++ [a]} :=
  Iff.rfl

theorem isDefiniteOn_iff {U : Finset α} {L : Language α} :
    IsDefiniteOn U L ↔
      ∃ A B : Finset (List α),
        (∀ w ∈ A, w ∈ alphabetStar U) ∧
        (∀ w ∈ B, w ∈ alphabetStar U) ∧
        L = (A : Set (List α)) ∪ {w : List α | ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b} :=
  Iff.rfl

theorem isRegularOn_iff {U : Finset α} {L : Language α} :
    IsRegularOn U L ↔ OverAlphabet U L ∧ L.IsRegular := Iff.rfl

theorem isSuffixClosedOn_iff {U : Finset α} {L : Language α} :
    IsSuffixClosedOn U L ↔ IsRegularOn U L ∧ ∀ x y : List α, x ++ y ∈ L → y ∈ L := Iff.rfl

theorem isOrderedOn_iff {U : Finset α} {L : Language α} :
    IsOrderedOn U L ↔
      OverAlphabet U L ∧
      ∃ (σ : Type) (_ : Fintype σ) (_ : LinearOrder σ) (M : DFA (↑U) σ),
        (∀ a : ↑U, Monotone (fun s ↦ M.step s a)) ∧
        L = Language.map Subtype.val M.accepts := Iff.rfl

theorem isCommutativeOn_iff {U : Finset α} {L : Language α} :
    IsCommutativeOn U L ↔ IsRegularOn U L ∧ ∀ w₁ w₂ : List α, w₁.Perm w₂ → w₁ ∈ L → w₂ ∈ L :=
  Iff.rfl

theorem isCircularOn_iff {U : Finset α} {L : Language α} :
    IsCircularOn U L ↔ IsRegularOn U L ∧ ∀ u v : List α, u ++ v ∈ L → v ++ u ∈ L := Iff.rfl

theorem isNonCountingOn_iff {U : Finset α} {L : Language α} :
    IsNonCountingOn U L ↔
      IsRegularOn U L ∧
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ x y z : List α,
          x ++ wordPow y k ++ z ∈ L ↔ x ++ wordPow y (k + 1) ++ z ∈ L := Iff.rfl

theorem isPowerSeparatingOn_iff {U : Finset α} {L : Language α} :
    IsPowerSeparatingOn U L ↔
      IsRegularOn U L ∧
      ∃ m : ℕ, 1 ≤ m ∧
        ∀ x : List α,
          (∀ n : ℕ, m ≤ n → wordPow x n ∉ L) ∨ (∀ n : ℕ, m ≤ n → wordPow x n ∈ L) := Iff.rfl

theorem isUnionFreeOn_iff {U : Finset α} {L : Language α} :
    IsUnionFreeOn U L ↔
      OverAlphabet U L ∧
      ∃ r : RegularExpression (↑U), IsUnionFreeExpr r ∧ L = Language.map Subtype.val r.matches' :=
  Iff.rfl

theorem isSLTOn_iff {k : ℕ} {U : Finset α} {L : Language α} :
    IsSLTOn k U L ↔
      1 ≤ k ∧
      OverAlphabet U L ∧
      ∃ B I E F : Finset (List α),
        (∀ w ∈ B, w ∈ alphabetStar U ∧ w.length = k) ∧
        (∀ w ∈ I, w ∈ alphabetStar U ∧ w.length = k) ∧
        (∀ w ∈ E, w ∈ alphabetStar U ∧ w.length = k) ∧
        (∀ w ∈ F, w ∈ alphabetStar U ∧ w.length < k) ∧
        L = sltLanguage k (B : Set (List α)) (I : Set (List α))
              (E : Set (List α)) (F : Set (List α)) := Iff.rfl

theorem isSLTAllOn_iff {U : Finset α} {L : Language α} :
    IsSLTAllOn U L ↔ ∃ k : ℕ, 1 ≤ k ∧ IsSLTOn k U L := Iff.rfl

theorem mem_familyClass_iff {F : Finset α → Language α → Prop} {L : Language α} :
    L ∈ familyClass F ↔ ∃ U : Finset α, F U L := Iff.rfl

theorem mem_fin_iff {L : Language α} : L ∈ FIN ↔ ∃ U : Finset α, IsFiniteOn U L := Iff.rfl
theorem mem_mon_iff {L : Language α} : L ∈ MON ↔ ∃ U : Finset α, IsMonoidalOn U L := Iff.rfl
theorem mem_nil_iff {L : Language α} : L ∈ NIL ↔ ∃ U : Finset α, IsNilpotentOn U L := Iff.rfl
theorem mem_comb_iff {L : Language α} : L ∈ COMB ↔ ∃ U : Finset α, IsCombinationalOn U L := Iff.rfl
theorem mem_def_iff {L : Language α} : L ∈ DEF ↔ ∃ U : Finset α, IsDefiniteOn U L := Iff.rfl
theorem mem_suf_iff {L : Language α} : L ∈ SUF ↔ ∃ U : Finset α, IsSuffixClosedOn U L := Iff.rfl
theorem mem_ord_iff {L : Language α} : L ∈ ORD ↔ ∃ U : Finset α, IsOrderedOn U L := Iff.rfl
theorem mem_comm_iff {L : Language α} : L ∈ COMM ↔ ∃ U : Finset α, IsCommutativeOn U L := Iff.rfl
theorem mem_circ_iff {L : Language α} : L ∈ CIRC ↔ ∃ U : Finset α, IsCircularOn U L := Iff.rfl
theorem mem_nc_iff {L : Language α} : L ∈ NC ↔ ∃ U : Finset α, IsNonCountingOn U L := Iff.rfl
theorem mem_ps_iff {L : Language α} : L ∈ PS ↔ ∃ U : Finset α, IsPowerSeparatingOn U L := Iff.rfl
theorem mem_uf_iff {L : Language α} : L ∈ UF ↔ ∃ U : Finset α, IsUnionFreeOn U L := Iff.rfl
theorem mem_slt_iff {k : ℕ} {L : Language α} : L ∈ SLT k ↔ ∃ U : Finset α, IsSLTOn k U L := Iff.rfl
theorem mem_sltAll_iff {L : Language α} : L ∈ SLTAll ↔ ∃ U : Finset α, IsSLTAllOn U L := Iff.rfl
theorem mem_reg_iff {L : Language α} : L ∈ REG ↔ ∃ U : Finset α, IsRegularOn U L := Iff.rfl

theorem validGrammarOn_iff {F : Finset α → Language α → Prop} {G : ContextualGrammar α} :
    ValidGrammarOn F G ↔
      (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
      (∀ p ∈ G.rules,
        (∃ U : Finset α, U ⊆ G.alphabet ∧ F U p.selection) ∧
        (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet)) :=
  Iff.rfl

theorem validGrammar_iff {X : Set (Language α)} {G : ContextualGrammar α} :
    ValidGrammar X G ↔
      (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
      (∀ p ∈ G.rules,
        OverAlphabet G.alphabet p.selection ∧ p.selection ∈ X ∧
        (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet)) :=
  Iff.rfl

theorem validGrammarFull_iff {F : Finset α → Language α → Prop} {G : ContextualGrammar α} :
    ValidGrammarFull F G ↔
      (∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet) ∧
      (∀ p ∈ G.rules,
        F G.alphabet p.selection ∧
        (∀ c ∈ p.contexts, c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet)) :=
  Iff.rfl

theorem extStep_iff {G : ContextualGrammar α} {x y : List α} :
    ExtStep G x y ↔ ∃ p ∈ G.rules, x ∈ p.selection ∧ ∃ c ∈ p.contexts, y = c.1 ++ x ++ c.2 :=
  Iff.rfl

theorem intStep_iff {G : ContextualGrammar α} {x y : List α} :
    IntStep G x y ↔
      ∃ x₁ x₂ x₃ : List α, x = x₁ ++ x₂ ++ x₃ ∧
        ∃ p ∈ G.rules, x₂ ∈ p.selection ∧ ∃ c ∈ p.contexts,
          y = x₁ ++ c.1 ++ x₂ ++ c.2 ++ x₃ :=
  Iff.rfl

theorem extDerives_iff {G : ContextualGrammar α} {x y : List α} :
    ExtDerives G x y ↔ Relation.ReflTransGen (ExtStep G) x y := Iff.rfl

theorem intDerives_iff {G : ContextualGrammar α} {x y : List α} :
    IntDerives G x y ↔ Relation.ReflTransGen (IntStep G) x y := Iff.rfl

theorem mem_extLanguage_iff {G : ContextualGrammar α} {z : List α} :
    z ∈ extLanguage G ↔ ∃ x ∈ G.axioms, ExtDerives G x z := Iff.rfl

theorem mem_intLanguage_iff {G : ContextualGrammar α} {z : List α} :
    z ∈ intLanguage G ↔ ∃ x ∈ G.axioms, IntDerives G x z := Iff.rfl

theorem mem_ec_iff {X : Set (Language α)} {L : Language α} :
    L ∈ EC X ↔ ∃ G : ContextualGrammar α, ValidGrammar X G ∧ extLanguage G = L := Iff.rfl

theorem mem_ic_iff {X : Set (Language α)} {L : Language α} :
    L ∈ IC X ↔ ∃ G : ContextualGrammar α, ValidGrammar X G ∧ intLanguage G = L := Iff.rfl

theorem mem_icFull_iff {F : Finset α → Language α → Prop} {L : Language α} :
    L ∈ ICFull F ↔ ∃ G : ContextualGrammar α, ValidGrammarFull F G ∧ intLanguage G = L := Iff.rfl

end Papers.arxiv_2208_14725
