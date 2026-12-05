module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Chattopadhyay, Arnab Chakrabarti,
   "Optimal Codeword Construction for DNA-based Finite Automata", arXiv:2206.01926,
   https://arxiv.org/abs/2206.01926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for DNA-Based Finite Automaton Codewords

This module formalizes the foundational definitions from Sections 2 and 4 of
Anupam Chattopadhyay and Arnab Chakrabarti,
*"Optimal Codeword Construction for DNA-based Finite Automata"* (`arXiv:2206.01926`,
`main.tex`):

- Paired alphabets `PairedAlphabet α` (`main.tex:437`) and the concrete DNA nucleotide alphabet
  `DNABase` (`{A, C, G, T}`) with Watson-Crick pairing `A ↔ T`, `C ↔ G` (`main.tex:365, 434-437`).
- Fixed-length words `Fin p → α`, contiguous length-`l` subwords `subwordAt` and `subwords`
  ($\mathrm{sub}_l(w)$), pointwise word complements `wordComp` ($\bar{w}$) and `compSubwords`
  ($\mathrm{comp}_l(w)$), and Watson-Crick palindromes `IsPalindrome` (`main.tex:437`).
- `(p, l)`-valid words `IsValidWord` (`main.tex:441-445`) and `(p, l)`-distinguished languages
  `IsDistinguished` (`main.tex:446-450`), together with their characterization in terms of
  Rules 1-4 (`main.tex:446, 473-483`).

All definitions and results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_01926

/-! ## Paired Alphabets and the DNA Alphabet -/

/-- A paired alphabet $(\Sigma, P)$ (`main.tex:437`): an alphabet equipped with a
fixed-point-free involution `comp` assigning to each letter its unique distinct partner. -/
@[ext]
structure PairedAlphabet (α : Type*) where
  /-- The complementation involution on letters. -/
  comp : α → α
  /-- Taking the complement twice returns the original letter. -/
  comp_comp : ∀ a : α, comp (comp a) = a
  /-- No letter is its own complement. -/
  comp_ne : ∀ a : α, comp a ≠ a

namespace PairedAlphabet

variable {α : Type*} (P : PairedAlphabet α)

/-- The complementation map of a paired alphabet is involutive. -/
theorem comp_involutive : Function.Involutive P.comp := P.comp_comp

/-- The complementation map of a paired alphabet is injective. -/
theorem comp_injective : Function.Injective P.comp := P.comp_involutive.injective

/-- The complementation map of a paired alphabet is bijective. -/
theorem comp_bijective : Function.Bijective P.comp := P.comp_involutive.bijective

/-- The pairing relation $P \subseteq \Sigma \times \Sigma$ induced by a paired alphabet
(`main.tex:437`): `(a, b)` is in the pairing iff `P.comp a = b`. -/
def pairingRel (a b : α) : Prop := P.comp a = b

theorem pairingRel_iff {a b : α} : P.pairingRel a b ↔ P.comp a = b := Iff.rfl

/-- The pairing relation is symmetric. -/
theorem pairingRel_symm {a b : α} : P.pairingRel a b ↔ P.pairingRel b a := by
  constructor <;> intro h
  · rw [pairingRel_iff] at h ⊢
    rw [← h, P.comp_comp]
  · rw [pairingRel_iff] at h ⊢
    rw [← h, P.comp_comp]

/-- The pairing relation is irreflexive. -/
theorem pairingRel_irrefl (a : α) : ¬ P.pairingRel a a := P.comp_ne a

/-- Every letter appears with a unique partner in the pairing relation. -/
theorem existsUnique_pairingRel (a : α) : ∃! b : α, P.pairingRel a b :=
  ⟨P.comp a, rfl, fun _ hb ↦ hb.symm⟩

/-- Every finite paired alphabet has even cardinality (its elements partition into
complementary pairs `{a, comp a}`). -/
theorem even_card [Fintype α] (P : PairedAlphabet α) : Even (Fintype.card α) := by
  classical
  let s : Finset (Finset α) := Finset.univ.image fun a ↦ ({a, P.comp a} : Finset α)
  have hcard2 : ∀ t ∈ s, t.card = 2 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, -, rfl⟩
    exact Finset.card_pair (P.comp_ne a).symm
  have hdisj : (s : Set (Finset α)).PairwiseDisjoint id := by
    intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨b, -, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    apply hne
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · subst h; rfl
    · rw [h, P.comp_comp, Finset.pair_comm]
    · rw [← h, P.comp_comp, Finset.pair_comm]
    · have hab : a = b := P.comp_injective h
      subst hab; rfl
  have hbiUnion : s.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨{x, P.comp x}, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_insert_self _ _⟩
  have hsum : Fintype.card α = 2 * s.card := by
    calc
      Fintype.card α = (Finset.univ : Finset α).card := rfl
      _ = (s.biUnion id).card := by rw [hbiUnion]
      _ = ∑ t ∈ s, t.card := Finset.card_biUnion hdisj
      _ = ∑ _t ∈ s, 2 := Finset.sum_congr rfl hcard2
      _ = s.card * 2 := by simp
      _ = 2 * s.card := Nat.mul_comm _ _
  exact ⟨s.card, by omega⟩

end PairedAlphabet

/-- The four DNA nucleotides `{A, C, G, T}` (`main.tex:365, 434`). -/
inductive DNABase : Type
  | A | C | G | T
  deriving DecidableEq, Repr

/-- `Fintype` instance for `DNABase`. -/
instance instFintypeDNABase : Fintype DNABase where
  elems := {.A, .C, .G, .T}
  complete x := by cases x <;> simp

/-- `Inhabited` instance for `DNABase`. -/
instance instInhabitedDNABase : Inhabited DNABase := ⟨.A⟩

/-- The DNA nucleotide alphabet has cardinality `4`. -/
@[simp]
theorem card_dnaBase : Fintype.card DNABase = 4 := rfl

/-- Watson-Crick complementation on `DNABase`: `A ↔ T` and `C ↔ G` (`main.tex:365, 437`). -/
@[expose]
def dnaComp : DNABase → DNABase
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

@[simp]
theorem dnaComp_A : dnaComp .A = .T := rfl

@[simp]
theorem dnaComp_C : dnaComp .C = .G := rfl

@[simp]
theorem dnaComp_G : dnaComp .G = .C := rfl

@[simp]
theorem dnaComp_T : dnaComp .T = .A := rfl

@[simp]
theorem dnaComp_dnaComp (a : DNABase) : dnaComp (dnaComp a) = a := by
  cases a <;> rfl

theorem dnaComp_ne (a : DNABase) : dnaComp a ≠ a := by
  cases a <;> decide

/-- The Watson-Crick paired alphabet `({A, C, G, T}, {(A, T), (C, G), (T, A), (G, C)})`
(`main.tex:437`). -/
@[expose]
def dnaPairedAlphabet : PairedAlphabet DNABase where
  comp := dnaComp
  comp_comp := dnaComp_dnaComp
  comp_ne := dnaComp_ne

@[simp]
theorem dnaPairedAlphabet_comp (a : DNABase) : dnaPairedAlphabet.comp a = dnaComp a := rfl

/-! ## Subwords, Word Complements, and Watson-Crick Palindromes -/

section Words

variable {α : Type*}

/-- The contiguous length-`l` subword of `w : Fin p → α` starting at 0-based offset
`k : Fin (p - l + 1)` (`w[k+1, k+l]` in 1-based notation, `main.tex:437`). -/
@[expose]
def subwordAt {p l : ℕ} (hlp : l ≤ p) (w : Fin p → α) (k : Fin (p - l + 1)) : Fin l → α :=
  fun j ↦ w ⟨k.1 + j.1, by omega⟩

/-- The finite set $\mathrm{sub}_l(w)$ of all contiguous length-`l` subwords of `w`
(`main.tex:437`). -/
@[expose]
def subwords [DecidableEq α] {p l : ℕ} (hlp : l ≤ p) (w : Fin p → α) : Finset (Fin l → α) :=
  Finset.univ.image (subwordAt hlp w)

/-- Pointwise letter complement $\bar{w} = \bar{a}_1 \cdots \bar{a}_r$ of a word `w`
(`main.tex:437`). -/
@[expose]
def wordComp (P : PairedAlphabet α) {r : ℕ} (w : Fin r → α) : Fin r → α :=
  fun i ↦ P.comp (w i)

/-- The finite set $\mathrm{comp}_l(w)$ of complements of all length-`l` subwords of `w`
(`main.tex:437`). -/
@[expose]
def compSubwords [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (w : Fin p → α) : Finset (Fin l → α) :=
  (subwords hlp w).image (wordComp P)

/-- A length-`l` word $w = a_1 \cdots a_l$ is a Watson-Crick palindrome (`main.tex:437`) if
for all $1 \le i \le \lfloor l/2 \rfloor$, $a_i = \bar{a}_{l - i + 1}$ (in 0-based indices,
`w i = P.comp (w (l - 1 - i))` for all `i < l / 2`). -/
@[expose]
def IsPalindrome (P : PairedAlphabet α) {l : ℕ} (w : Fin l → α) : Prop :=
  ∀ i : Fin (l / 2), w ⟨i.1, by omega⟩ = P.comp (w ⟨l - 1 - i.1, by omega⟩)

/-- Decidability of `IsPalindrome` when the alphabet has decidable equality. -/
instance instDecidableIsPalindrome [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (w : Fin l → α) : Decidable (IsPalindrome P w) := by
  unfold IsPalindrome
  infer_instance

/-- The finite set of all non-palindromic words of length `l` over a finite paired alphabet. -/
def nonPalindromes [Fintype α] [DecidableEq α] (P : PairedAlphabet α) (l : ℕ) :
    Finset (Fin l → α) :=
  Finset.univ.filter fun w ↦ ¬ IsPalindrome P w

@[simp]
theorem mem_nonPalindromes [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    {w : Fin l → α} : w ∈ nonPalindromes P l ↔ ¬ IsPalindrome P w := by
  simp [nonPalindromes]

@[simp]
theorem wordComp_apply (P : PairedAlphabet α) {r : ℕ} (w : Fin r → α) (i : Fin r) :
    wordComp P w i = P.comp (w i) := rfl

@[simp]
theorem wordComp_wordComp (P : PairedAlphabet α) {r : ℕ} (w : Fin r → α) :
    wordComp P (wordComp P w) = w := by
  funext i
  exact P.comp_comp (w i)

theorem wordComp_involutive (P : PairedAlphabet α) (r : ℕ) :
    Function.Involutive (wordComp P (r := r)) :=
  wordComp_wordComp P

theorem wordComp_injective (P : PairedAlphabet α) (r : ℕ) :
    Function.Injective (wordComp P (r := r)) :=
  (wordComp_involutive P r).injective

/-- For any positive length `r ≥ 1`, no word equals its own pointwise complement. -/
theorem wordComp_ne_self (P : PairedAlphabet α) {r : ℕ} (hr : 1 ≤ r) (w : Fin r → α) :
    wordComp P w ≠ w := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  exact P.comp_ne (w ⟨0, by omega⟩) h0

/-- A word is a Watson-Crick palindrome iff its pointwise complement is a palindrome. -/
theorem isPalindrome_wordComp_iff (P : PairedAlphabet α) {l : ℕ} (w : Fin l → α) :
    IsPalindrome P (wordComp P w) ↔ IsPalindrome P w := by
  constructor <;> intro h i
  · have hi := h i
    simp only [wordComp_apply] at hi
    exact P.comp_injective hi
  · simp only [wordComp_apply]
    rw [h i]

/-- Every word of length `1` is vacuously a palindrome under `main.tex:437` since
$\lfloor 1/2 \rfloor = 0$. -/
theorem isPalindrome_of_length_one (P : PairedAlphabet α) (w : Fin 1 → α) :
    IsPalindrome P w :=
  fun i ↦ Fin.elim0 i

theorem subwordAt_apply {p l : ℕ} (hlp : l ≤ p) (w : Fin p → α)
    (k : Fin (p - l + 1)) (j : Fin l) :
    subwordAt hlp w k j = w ⟨k.1 + j.1, by omega⟩ := rfl

/-- For `w : Fin p → α`, `u ∈ subwords hlp w` iff `u` equals `subwordAt hlp w k` for some `k`. -/
theorem mem_subwords_iff [DecidableEq α] {p l : ℕ} {hlp : l ≤ p} {w : Fin p → α}
    {u : Fin l → α} : u ∈ subwords hlp w ↔ ∃ k : Fin (p - l + 1), subwordAt hlp w k = u := by
  simp [subwords]

theorem subwordAt_mem_subwords [DecidableEq α] {p l : ℕ} (hlp : l ≤ p) (w : Fin p → α)
    (k : Fin (p - l + 1)) : subwordAt hlp w k ∈ subwords hlp w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- If all `p - l + 1` length-`l` subwords of `w` are distinct, then `|sub_l(w)| = p - l + 1`. -/
theorem subwords_card_of_injective [DecidableEq α] {p l : ℕ} (hlp : l ≤ p) {w : Fin p → α}
    (hinj : Function.Injective (subwordAt hlp w)) :
    (subwords hlp w).card = p - l + 1 := by
  rw [subwords, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem mem_compSubwords_iff [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} {hlp : l ≤ p}
    {w : Fin p → α} {u : Fin l → α} :
    u ∈ compSubwords P hlp w ↔ wordComp P u ∈ subwords hlp w := by
  simp only [compSubwords, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [wordComp_wordComp] using hv
  · intro hu
    exact ⟨wordComp P u, hu, wordComp_wordComp P u⟩

theorem subwords_card_le [DecidableEq α] {p l : ℕ} (hlp : l ≤ p) (w : Fin p → α) :
    (subwords hlp w).card ≤ p - l + 1 := by
  simpa [subwords] using Finset.card_image_le (f := subwordAt hlp w) (s := Finset.univ)

theorem compSubwords_card [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (w : Fin p → α) : (compSubwords P hlp w).card = (subwords hlp w).card :=
  Finset.card_image_of_injective _ (wordComp_injective P l)

theorem subwords_union_compSubwords_card_le [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (w : Fin p → α) :
    (subwords hlp w ∪ compSubwords P hlp w).card ≤ 2 * (p - l + 1) := by
  calc
    (subwords hlp w ∪ compSubwords P hlp w).card
      ≤ (subwords hlp w).card + (compSubwords P hlp w).card := Finset.card_union_le _ _
    _ = 2 * (subwords hlp w).card := by rw [compSubwords_card]; omega
    _ ≤ 2 * (p - l + 1) := Nat.mul_le_mul_left 2 (subwords_card_le hlp w)

/-- The length-`p` word `w` is uniquely determined by its length-`l` subwords whenever `1 ≤ l ≤ p`.
In particular, if `w` and `w'` agree on their initial subwords, they need not be equal,
but if their subword sets are disjoint then `w ≠ w'`. -/
theorem ne_of_disjoint_subwords [DecidableEq α] {p l : ℕ} (hlp : l ≤ p) {w w' : Fin p → α}
    (hdisj : Disjoint (subwords hlp w) (subwords hlp w')) : w ≠ w' := by
  intro h
  subst h
  have h0 : subwordAt hlp w ⟨0, by omega⟩ ∈ subwords hlp w := subwordAt_mem_subwords hlp w _
  exact Finset.disjoint_left.mp hdisj h0 h0

/-- The length-`p₁` prefix of a length-`p₂` word (`p₁ ≤ p₂`). -/
@[expose]
def truncateWord {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (w : Fin p₂ → α) : Fin p₁ → α :=
  fun i ↦ w ⟨i.1, by omega⟩

theorem subwords_truncateWord_subset [DecidableEq α] {l p₁ p₂ : ℕ} (hlp₁ : l ≤ p₁)
    (hp : p₁ ≤ p₂) (w : Fin p₂ → α) :
    subwords hlp₁ (truncateWord hp w) ⊆ subwords (le_trans hlp₁ hp) w := by
  intro u hu
  rw [mem_subwords_iff] at hu ⊢
  rcases hu with ⟨k, rfl⟩
  refine ⟨⟨k.1, by omega⟩, ?_⟩
  funext j
  rfl

theorem compSubwords_truncateWord_subset [DecidableEq α] (P : PairedAlphabet α) {l p₁ p₂ : ℕ}
    (hlp₁ : l ≤ p₁) (hp : p₁ ≤ p₂) (w : Fin p₂ → α) :
    compSubwords P hlp₁ (truncateWord hp w) ⊆ compSubwords P (le_trans hlp₁ hp) w := by
  intro u hu
  rw [mem_compSubwords_iff] at hu ⊢
  exact subwords_truncateWord_subset hlp₁ hp w hu

/-! ## `(p, l)`-Valid Words and `(p, l)`-Distinguished Languages -/

/-- A word $w \in \Sigma^p$ is **$(p, l)$-valid** (`main.tex:441-445`) if:
1. $|\mathrm{sub}_l(w) \cup \mathrm{comp}_l(w)| = 2 (p - l + 1)$, and
2. no word in $\mathrm{sub}_l(w)$ is a Watson-Crick palindrome. -/
@[expose]
def IsValidWord [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (w : Fin p → α) : Prop :=
  (subwords hlp w ∪ compSubwords P hlp w).card = 2 * (p - l + 1) ∧
    ∀ u ∈ subwords hlp w, ¬ IsPalindrome P u

/-- Decidability of `IsValidWord`. -/
instance instDecidableIsValidWord [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (w : Fin p → α) : Decidable (IsValidWord P hlp w) := by
  unfold IsValidWord
  infer_instance

/-- Characterization of `IsValidWord` (`main.tex:446`): a word is `(p, l)`-valid iff its
`p - l + 1` length-`l` subwords are pairwise distinct, disjoint from their complements, and
contain no palindromes. -/
theorem isValidWord_iff [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (w : Fin p → α) :
    IsValidWord P hlp w ↔
      Function.Injective (subwordAt hlp w) ∧
        Disjoint (subwords hlp w) (compSubwords P hlp w) ∧
        ∀ u ∈ subwords hlp w, ¬ IsPalindrome P u := by
  constructor
  · rintro ⟨hcard, hnp⟩
    have hsub_le : (subwords hlp w).card ≤ p - l + 1 := subwords_card_le hlp w
    have hcomp_eq : (compSubwords P hlp w).card = (subwords hlp w).card :=
      compSubwords_card P hlp w
    have hunion_le : (subwords hlp w ∪ compSubwords P hlp w).card ≤
        (subwords hlp w).card + (compSubwords P hlp w).card := Finset.card_union_le _ _
    have hsub_eq : (subwords hlp w).card = p - l + 1 := by omega
    have hdisj_card : (subwords hlp w ∪ compSubwords P hlp w).card =
        (subwords hlp w).card + (compSubwords P hlp w).card := by omega
    have hdisj : Disjoint (subwords hlp w) (compSubwords P hlp w) :=
      Finset.card_union_eq_card_add_card.mp hdisj_card
    have hinj : Function.Injective (subwordAt hlp w) := by
      have hfin : (Finset.univ.image (subwordAt hlp w)).card =
          (Finset.univ : Finset (Fin (p - l + 1))).card := by
        simpa [subwords] using hsub_eq
      have hinjOn := Finset.injOn_of_card_image_eq hfin
      intro k₁ k₂ hk
      exact hinjOn (Finset.mem_univ k₁) (Finset.mem_univ k₂) hk
    exact ⟨hinj, hdisj, hnp⟩
  · rintro ⟨hinj, hdisj, hnp⟩
    refine ⟨?_, hnp⟩
    rw [Finset.card_union_of_disjoint hdisj, compSubwords_card, subwords,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

/-- In a `(p, l)`-valid word, neither any subword nor any complement of a subword is a
palindrome. -/
theorem IsValidWord.not_palindrome_mem_union [DecidableEq α] {P : PairedAlphabet α} {p l : ℕ}
    {hlp : l ≤ p} {w : Fin p → α} (hw : IsValidWord P hlp w) {u : Fin l → α}
    (hu : u ∈ subwords hlp w ∪ compSubwords P hlp w) : ¬ IsPalindrome P u := by
  rcases Finset.mem_union.mp hu with hsub | hcomp
  · exact hw.2 u hsub
  · rw [mem_compSubwords_iff] at hcomp
    intro hpal
    exact hw.2 (wordComp P u) hcomp ((isPalindrome_wordComp_iff P u).mpr hpal)

/-- Every prefix of length `p₁` (`l ≤ p₁ ≤ p₂`) of a `(p₂, l)`-valid word is `(p₁, l)`-valid. -/
theorem IsValidWord.truncate [DecidableEq α] {P : PairedAlphabet α} {l p₁ p₂ : ℕ}
    (hlp₁ : l ≤ p₁) (hp : p₁ ≤ p₂) {w : Fin p₂ → α} (hw : IsValidWord P (le_trans hlp₁ hp) w) :
    IsValidWord P hlp₁ (truncateWord hp w) := by
  rw [isValidWord_iff] at hw ⊢
  rcases hw with ⟨hinj, hdisj, hnp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    have h' : subwordAt (le_trans hlp₁ hp) w ⟨k₁.1, by omega⟩ =
        subwordAt (le_trans hlp₁ hp) w ⟨k₂.1, by omega⟩ := by
      funext j
      exact congrFun hk j
    have hval := congrArg Fin.val (hinj h')
    exact Fin.ext hval
  · exact hdisj.mono (subwords_truncateWord_subset hlp₁ hp w)
      (compSubwords_truncateWord_subset P hlp₁ hp w)
  · intro u hu
    exact hnp u (subwords_truncateWord_subset hlp₁ hp w hu)

/-- A language $L \subseteq \Sigma^p$ is **$(p, l)$-distinguished** (`main.tex:446-450`) if:
1. every word in `L` is `(p, l)`-valid, and
2. for all distinct $w, w' \in L$,
   $(\mathrm{sub}_l(w) \cup \mathrm{comp}_l(w)) \cap (\mathrm{sub}_l(w') \cup \mathrm{comp}_l(w'))
   = \emptyset$. -/
@[expose]
def IsDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (L : Finset (Fin p → α)) : Prop :=
  (∀ w ∈ L, IsValidWord P hlp w) ∧
    ∀ w ∈ L, ∀ w' ∈ L, w ≠ w' →
      Disjoint (subwords hlp w ∪ compSubwords P hlp w)
        (subwords hlp w' ∪ compSubwords P hlp w')

/-- Decidability of `IsDistinguished`. -/
instance instDecidableIsDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (L : Finset (Fin p → α)) : Decidable (IsDistinguished P hlp L) := by
  unfold IsDistinguished
  infer_instance

/-- The empty language is `(p, l)`-distinguished. -/
theorem isDistinguished_empty [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) :
    IsDistinguished P hlp (∅ : Finset (Fin p → α)) := by
  refine ⟨?_, ?_⟩ <;> simp

/-- Every subset of a `(p, l)`-distinguished language is `(p, l)`-distinguished. -/
theorem IsDistinguished.subset [DecidableEq α] {P : PairedAlphabet α} {p l : ℕ} {hlp : l ≤ p}
    {L L' : Finset (Fin p → α)} (hL : IsDistinguished P hlp L) (hsub : L' ⊆ L) :
    IsDistinguished P hlp L' :=
  ⟨fun w hw ↦ hL.1 w (hsub hw),
   fun w hw w' hw' hne ↦ hL.2 w (hsub hw) w' (hsub hw') hne⟩

/-- Rules 1-4 characterization of a `(p, l)`-distinguished language (`main.tex:473-483`):
`L` is `(p, l)`-distinguished iff (Rule 1) no sticky end is a palindrome, (Rule 2) sticky ends
are unique within each word and across distinct words, and (Rule 3) no complement of a sticky
end occurs as a sticky end of the same or another word. -/
theorem isDistinguished_iff_rules [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (L : Finset (Fin p → α)) :
    IsDistinguished P hlp L ↔
      (∀ w ∈ L, ∀ u ∈ subwords hlp w, ¬ IsPalindrome P u) ∧
      (∀ w ∈ L, Function.Injective (subwordAt hlp w)) ∧
      (∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → Disjoint (subwords hlp w) (subwords hlp w')) ∧
      (∀ w ∈ L, ∀ w' ∈ L, Disjoint (subwords hlp w) (compSubwords P hlp w')) := by
  constructor
  · intro hL
    refine ⟨fun w hw ↦ (hL.1 w hw).2,
      fun w hw ↦ ((isValidWord_iff P hlp w).mp (hL.1 w hw)).1,
      fun w hw w' hw' hne ↦ (hL.2 w hw w' hw' hne).mono
        Finset.subset_union_left Finset.subset_union_left,
      fun w hw w' hw' ↦ ?_⟩
    by_cases heq : w = w'
    · subst heq
      exact ((isValidWord_iff P hlp w).mp (hL.1 w hw)).2.1
    · exact (hL.2 w hw w' hw' heq).mono Finset.subset_union_left Finset.subset_union_right
  · rintro ⟨hR1, hR2a, hR2b, hR3⟩
    refine ⟨fun w hw ↦ (isValidWord_iff P hlp w).mpr ⟨hR2a w hw, hR3 w hw w hw, hR1 w hw⟩,
      fun w hw w' hw' hne ↦ ?_⟩
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hR2b w hw w' hw' hne, hR3 w hw w' hw'⟩, ⟨(hR3 w' hw' w hw).symm, ?_⟩⟩
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_compSubwords_iff] at hu hu'
    exact Finset.disjoint_left.mp (hR2b w hw w' hw' hne) hu hu'

/-- Rule 2 encompasses Rule 4 (`main.tex:483`): if a family of length-`p` codewords has
pairwise disjoint length-`l` subword sets, then all codewords in the family are distinct. -/
theorem rule2_implies_rule4 [DecidableEq α] {ι : Type*} {p l : ℕ} (hlp : l ≤ p)
    (code : ι → (Fin p → α))
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (subwords hlp (code i)) (subwords hlp (code j))) :
    Function.Injective code := by
  intro i j hij
  by_contra hne
  exact ne_of_disjoint_subwords hlp (hdisj i j hne) hij

/-- Truncating every word in a `(p₂, l)`-distinguished language to its length-`p₁` prefix
(`l ≤ p₁ ≤ p₂`) is injective on `L` and produces a `(p₁, l)`-distinguished language of the
exact same cardinality (`main.tex:652`). -/
theorem isDistinguished_image_truncateWord [DecidableEq α] {P : PairedAlphabet α}
    {l p₁ p₂ : ℕ} (hlp₁ : l ≤ p₁) (hp : p₁ ≤ p₂) {L : Finset (Fin p₂ → α)}
    (hL : IsDistinguished P (le_trans hlp₁ hp) L) :
    IsDistinguished P hlp₁ (L.image (truncateWord hp)) ∧
      (L.image (truncateWord hp)).card = L.card := by
  have hinj : Set.InjOn (truncateWord hp) (L : Set (Fin p₂ → α)) := by
    intro w hw w' hw' htr
    by_contra hne
    have hdisj := (hL.2 w hw w' hw' hne).mono
      Finset.subset_union_left Finset.subset_union_left
    have hdisj' := hdisj.mono (subwords_truncateWord_subset hlp₁ hp w)
      (subwords_truncateWord_subset hlp₁ hp w')
    exact ne_of_disjoint_subwords hlp₁ hdisj' htr
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact (hL.1 w hw).truncate hlp₁ hp
  · intro u hu u' hu' hne
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hu' with ⟨w', hw', rfl⟩
    have hww' : w ≠ w' := fun h ↦ hne (congrArg (truncateWord hp) h)
    exact (hL.2 w hw w' hw' hww').mono
      (Finset.union_subset_union (subwords_truncateWord_subset hlp₁ hp w)
        (compSubwords_truncateWord_subset P hlp₁ hp w))
      (Finset.union_subset_union (subwords_truncateWord_subset hlp₁ hp w')
        (compSubwords_truncateWord_subset P hlp₁ hp w'))

end Words

end Papers.arxiv_2206_01926
