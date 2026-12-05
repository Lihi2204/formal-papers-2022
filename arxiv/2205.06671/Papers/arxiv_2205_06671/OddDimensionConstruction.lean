module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debabani Chowdhury, Debesh K. Das, Bhargab
   B. Bhattacharya, "Improved Upper Bound on Independent Domination Number for Hypercubes",
   arXiv:2205.06671 (v1), https://arxiv.org/abs/2205.06671. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Odd-Dimension Hypercube Independent Domination Construction ($Q_p \to Q_{2p+1}$)

This module formalizes Section 4 of Debabani Chowdhury, Debesh K. Das, and Bhargab B.
Bhattacharya, *"Improved Upper Bound on Independent Domination Number for Hypercubes"*
(`arXiv:2205.06671v1`), under standard Lean axioms. Given an independent dominating set $S_p$ of
the $p$-dimensional hypercube $Q_p$, Procedure 2 constructs an independent dominating set $S_n$ of
$Q_n$ for $n = 2p + 1$ of cardinality $|S_n| = 2^p |S_p|$, yielding the exact formula
$\alpha_n = 2^{n-k}$ for $n = 2^k - 1$ ($k > 0$) and explicit minimum independent dominating sets
for $Q_3$ and $Q_7$.

## Main declarations

- **Parity bit and conditional complement** (Procedure 2, Steps 7 and 9):
  - `Papers.arxiv_2205_06671.wordParity`, `Papers.arxiv_2205_06671.wordParity_def`,
    `Papers.arxiv_2205_06671.wordParity_eq_true_iff`,
    `Papers.arxiv_2205_06671.wordParity_eq_false_iff`,
    `Papers.arxiv_2205_06671.wordParity_zero`,
    `Papers.arxiv_2205_06671.wordParity_update_not`,
    `Papers.arxiv_2205_06671.two_le_hammingDist_of_ne_of_wordParity_eq`.
  - `Papers.arxiv_2205_06671.condComplement`, `Papers.arxiv_2205_06671.condComplement_def`,
    `Papers.arxiv_2205_06671.condComplement_apply`,
    `Papers.arxiv_2205_06671.condComplement_eq_xor`,
    `Papers.arxiv_2205_06671.condComplement_cancel_left`,
    `Papers.arxiv_2205_06671.condComplement_self`,
    `Papers.arxiv_2205_06671.condComplement_comm`,
    `Papers.arxiv_2205_06671.condComplement_injective_right`,
    `Papers.arxiv_2205_06671.hammingDist_condComplement_left`,
    `Papers.arxiv_2205_06671.condComplement_update_not_left`.
- **Procedure 2 vector layout and set construction**:
  - `Papers.arxiv_2205_06671.procedure2Vector`,
    `Papers.arxiv_2205_06671.procedure2Vector_def`,
    `Papers.arxiv_2205_06671.procedure2Vector_low`,
    `Papers.arxiv_2205_06671.procedure2Vector_mid`,
    `Papers.arxiv_2205_06671.procedure2Vector_msb`.
  - `Papers.arxiv_2205_06671.splitOddDimEquiv`,
    `Papers.arxiv_2205_06671.splitOddDimEquiv_procedure2Vector`,
    `Papers.arxiv_2205_06671.hammingDist_eq_add_of_splitOddDimEquiv`,
    `Papers.arxiv_2205_06671.procedure2Vector_injective`,
    `Papers.arxiv_2205_06671.procedure2Embedding`.
  - `Papers.arxiv_2205_06671.procedure2`, `Papers.arxiv_2205_06671.procedure2_def`,
    `Papers.arxiv_2205_06671.mem_procedure2`, `Papers.arxiv_2205_06671.card_procedure2`.
- **Independence, domination, and recursion bound** (Lemma 4 `\label{odd_lemma1}`,
  Theorem 1 `\label{odd_lemma2}`):
  - `Papers.arxiv_2205_06671.hammingDist_procedure2Vector_same_left`,
    `Papers.arxiv_2205_06671.two_le_hammingDist_procedure2Vector_of_ne_of_wordParity_eq`,
    `Papers.arxiv_2205_06671.two_le_hammingDist_procedure2Vector_of_wordParity_ne`.
  - `Papers.arxiv_2205_06671.isIndepSet_procedure2`,
    `Papers.arxiv_2205_06671.isDominatingSet_procedure2`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_procedure2`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_two_mul_add_one_le`.
- **Exact independent domination number for $n = 2^k - 1$** (Lemma 5):
  - `Papers.arxiv_2205_06671.le_two_pow_sub_one`,
    `Papers.arxiv_2205_06671.two_mul_pow_two_sub_one_add_one`,
    `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_pow_two_sub_one`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_pow_two_sub_one`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one`.
- **Worked examples from Example 1, Table 1, and Figure 1**:
  - `Papers.arxiv_2205_06671.table1Set3`, `Papers.arxiv_2205_06671.figure1Set3`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_table1Set3`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_figure1Set3`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_seven`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_procedure2_table1Set3`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_procedure2_figure1Set3`,
    `Papers.arxiv_2205_06671.figure1_vector_example`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.06671v1`, Section 4,
lines 272–548):
- Procedure 2 (`\label{algo}`, lines 281–300): `wordParity`, `condComplement`,
  `procedure2Vector`, `procedure2`.
- Example 1 (lines 301–305), Table 1 (`\label{table_construct}`, lines 400–443), and Figure 1
  (`\label{from s_3 to s_7}`, lines 446–548): `table1Set3`, `figure1Set3`,
  `isIndepDominatingSet_procedure2_table1Set3`, `isIndepDominatingSet_procedure2_figure1Set3`,
  `figure1_vector_example`.
- Lemma 4 (`\label{odd_lemma1}`, line 306): `card_procedure2`.
- Theorem 1 (`\label{odd_lemma2}`, lines 312–390): `isIndepSet_procedure2`,
  `isDominatingSet_procedure2`, `isIndepDominatingSet_procedure2`,
  `indepDominationNumber_hypercubeGraph_two_mul_add_one_le`.
- Lemma 5 (line 393): `indepDominationNumber_hypercubeGraph_pow_two_sub_one`,
  `indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_06671

/-! ### 1. Binary Parity Bit and Conditional Complement -/

/-- The binary parity bit of a $p$-bit word `a : Fin p → Bool`, equal to `false` (`0`) when
the Hamming weight `hammingDist a (fun _ ↦ false)` is even and `true` (`1`) when it is odd. -/
def wordParity {p : ℕ} (a : Fin p → Bool) : Bool :=
  decide (Odd (hammingDist a (fun _ ↦ false)))

lemma wordParity_def {p : ℕ} (a : Fin p → Bool) :
    wordParity a = decide (Odd (hammingDist a (fun _ ↦ false))) := rfl

@[simp, grind =]
theorem wordParity_eq_true_iff {p : ℕ} {a : Fin p → Bool} :
    wordParity a = true ↔ Odd (hammingDist a (fun _ ↦ false)) :=
  decide_eq_true_iff

@[simp, grind =]
theorem wordParity_eq_false_iff {p : ℕ} {a : Fin p → Bool} :
    wordParity a = false ↔ Even (hammingDist a (fun _ ↦ false)) := by
  rw [wordParity, decide_eq_false_iff_not, Nat.not_odd_iff_even]

@[simp]
theorem wordParity_zero (p : ℕ) : wordParity (fun _ : Fin p ↦ false) = false := by
  rw [wordParity_eq_false_iff, hammingDist_self]
  exact Even.zero

/-- Flipping a single coordinate of a Boolean word flips its parity bit. -/
theorem wordParity_update_not {p : ℕ} (a : Fin p → Bool) (j : Fin p) :
    wordParity (Function.update a j (!a j)) = !wordParity a := by
  have hodd :
      Odd (hammingDist (Function.update a j (!a j)) (fun _ ↦ false)) ↔
        ¬ Odd (hammingDist a (fun _ ↦ false)) := by
    by_cases haj : a j = false
    · have hfilter :
          (Finset.univ.filter fun i : Fin p ↦ Function.update a j (!a j) i ≠ false) =
            insert j (Finset.univ.filter fun i : Fin p ↦ a i ≠ false) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [haj]
        · simp [hij]
      have hnotmem : j ∉ Finset.univ.filter fun i : Fin p ↦ a i ≠ false := by simp [haj]
      have hnorm :
          hammingDist (Function.update a j (!a j)) (fun _ ↦ false) =
            hammingDist a (fun _ ↦ false) + 1 := by
        simpa only [hammingDist, hfilter] using Finset.card_insert_of_notMem hnotmem
      rw [hnorm, Nat.odd_add_one]
    · have haj' : a j = true := Bool.eq_true_of_not_eq_false haj
      have hfilter :
          (Finset.univ.filter fun i : Fin p ↦ Function.update a j (!a j) i ≠ false) =
            (Finset.univ.filter fun i : Fin p ↦ a i ≠ false).erase j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [haj']
        · simp [hij]
      have hmem : j ∈ Finset.univ.filter fun i : Fin p ↦ a i ≠ false := by simp [haj']
      have hnorm :
          hammingDist (Function.update a j (!a j)) (fun _ ↦ false) + 1 =
            hammingDist a (fun _ ↦ false) := by
        simpa only [hammingDist, hfilter] using Finset.card_erase_add_one hmem
      rw [← hnorm, Nat.odd_add_one, not_not]
  cases h : wordParity a
  · rw [Bool.not_false, wordParity_eq_true_iff, hodd, Nat.not_odd_iff_even]
    exact wordParity_eq_false_iff.mp h
  · rw [Bool.not_true, wordParity_eq_false_iff, ← Nat.not_odd_iff_even, hodd, not_not]
    exact wordParity_eq_true_iff.mp h

/-- Two distinct Boolean words with the same parity bit have Hamming distance at least `2`. -/
theorem two_le_hammingDist_of_ne_of_wordParity_eq {p : ℕ} {a₁ a₂ : Fin p → Bool}
    (hne : a₁ ≠ a₂) (hpar : wordParity a₁ = wordParity a₂) :
    2 ≤ hammingDist a₁ a₂ := by
  have hpos : 0 < hammingDist a₁ a₂ := hammingDist_pos.mpr hne
  by_contra hlt
  have hdist : hammingDist a₁ a₂ = 1 := by omega
  have hadj : (SimpleGraph.hypercubeGraph p).Adj a₁ a₂ :=
    SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hdist
  obtain ⟨j, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
  rw [wordParity_update_not] at hpar
  exact Bool.not_ne_self (wordParity a₁) hpar.symm

/-- Coordinatewise conditional complement of `b` controlled by `a`: at coordinate `j`, negates
`b j` if `a j = true` and leaves `b j` unchanged if `a j = false`. -/
def condComplement {p : ℕ} (a b : Fin p → Bool) : Fin p → Bool :=
  fun j ↦ if a j then !b j else b j

lemma condComplement_def {p : ℕ} (a b : Fin p → Bool) :
    condComplement a b = fun j ↦ if a j then !b j else b j := rfl

@[simp, grind =]
lemma condComplement_apply {p : ℕ} (a b : Fin p → Bool) (j : Fin p) :
    condComplement a b j = if a j then !b j else b j := rfl

/-- `condComplement a b j` coincides with Boolean exclusive-or `xor (a j) (b j)`. -/
theorem condComplement_eq_xor {p : ℕ} (a b : Fin p → Bool) (j : Fin p) :
    condComplement a b j = xor (a j) (b j) := by
  simp only [condComplement_apply]
  cases a j <;> cases b j <;> rfl

/-- Conditional complement by `a` is an involution in its second argument. -/
@[simp]
theorem condComplement_cancel_left {p : ℕ} (a b : Fin p → Bool) :
    condComplement a (condComplement a b) = b := by
  ext j
  simp only [condComplement_apply]
  cases a j <;> cases b j <;> rfl

@[simp]
theorem condComplement_self {p : ℕ} (a : Fin p → Bool) :
    condComplement a a = fun _ ↦ false := by
  ext j
  simp only [condComplement_apply]
  cases a j <;> rfl

theorem condComplement_comm {p : ℕ} (a b : Fin p → Bool) :
    condComplement a b = condComplement b a := by
  ext j
  simp only [condComplement_apply]
  cases a j <;> cases b j <;> rfl

theorem condComplement_injective_right {p : ℕ} (a : Fin p → Bool) :
    Function.Injective (condComplement a) :=
  Function.LeftInverse.injective (condComplement_cancel_left a)

/-- Conditional complement by a fixed mask `a` preserves Hamming distance. -/
@[simp]
theorem hammingDist_condComplement_left {p : ℕ} (a b₁ b₂ : Fin p → Bool) :
    hammingDist (condComplement a b₁) (condComplement a b₂) = hammingDist b₁ b₂ := by
  have hiff : ∀ j : Fin p,
      (condComplement a b₁ j ≠ condComplement a b₂ j) ↔ (b₁ j ≠ b₂ j) := fun j ↦ by
    simp only [condComplement_apply]
    cases a j <;> cases b₁ j <;> cases b₂ j <;> decide
  simp only [hammingDist, hiff]

/-- Flipping coordinate `j` of the control word `a` flips coordinate `j` of `condComplement a b`. -/
theorem condComplement_update_not_left {p : ℕ} (a b : Fin p → Bool) (j : Fin p) :
    condComplement (Function.update a j (!a j)) b =
      Function.update (condComplement a b) j (!condComplement a b j) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [condComplement_apply, Function.update_self]
    cases a i <;> cases b i <;> rfl
  · simp [condComplement_apply, Function.update_of_ne hij]

/-- Symmetric update-negation law for `condComplement`: flipping coordinate `j` of `a` has the
same effect on `condComplement a b` as flipping coordinate `j` of `b`. -/
theorem condComplement_update_not_right {p : ℕ} (a b : Fin p → Bool) (j : Fin p) :
    condComplement a (Function.update b j (!b j)) =
      Function.update (condComplement a b) j (!condComplement a b j) := by
  rw [condComplement_comm a, condComplement_update_not_left, condComplement_comm b]

/-! ### 2. Odd-Dimension $(2p + 1)$-Bit Vector Layout and Block Decomposition -/

/-- The $(2p + 1)$-bit vector constructed from a mask word `a : Fin p → Bool` ($A^N$) and a base
word `s : Fin p → Bool` ($s^p_k$):
- coordinates `0 ≤ i < p` store `condComplement a s`,
- coordinates `p ≤ i < 2p` store `a`, and
- the most significant bit `i = 2p` stores `wordParity a`. -/
def procedure2Vector {p : ℕ} (a s : Fin p → Bool) : Fin (2 * p + 1) → Bool :=
  fun i ↦
    if h₀ : i.1 < p then condComplement a s ⟨i.1, h₀⟩
    else if h₁ : i.1 < 2 * p then a ⟨i.1 - p, by omega⟩
    else wordParity a

lemma procedure2Vector_def {p : ℕ} (a s : Fin p → Bool) :
    procedure2Vector a s = fun i ↦
      if h₀ : i.1 < p then condComplement a s ⟨i.1, h₀⟩
      else if h₁ : i.1 < 2 * p then a ⟨i.1 - p, by omega⟩
      else wordParity a := rfl

@[simp]
theorem procedure2Vector_low {p : ℕ} (a s : Fin p → Bool) (j : Fin p) :
    procedure2Vector a s ⟨j.1, by omega⟩ = condComplement a s j := by
  simp [procedure2Vector, j.2]

@[simp]
theorem procedure2Vector_mid {p : ℕ} (a s : Fin p → Bool) (j : Fin p) :
    procedure2Vector a s ⟨j.1 + p, by omega⟩ = a j := by
  have h₀ : ¬ (j.1 + p < p) := by omega
  have h₁ : j.1 + p < 2 * p := by omega
  simp [procedure2Vector, h₀, h₁]

@[simp]
theorem procedure2Vector_msb {p : ℕ} (a s : Fin p → Bool) :
    procedure2Vector a s ⟨2 * p, by omega⟩ = wordParity a := by
  have h₀ : ¬ (2 * p < p) := by omega
  simp [procedure2Vector, h₀]

/-- Block decomposition equivalence splitting any $(2p + 1)$-bit word `w` into its MSB `w (2p)`,
middle $p$-bit block `fun j ↦ w (j + p)`, and low $p$-bit block `fun j ↦ w j`. -/
def splitOddDimEquiv (p : ℕ) :
    (Fin (2 * p + 1) → Bool) ≃ Bool × (Fin p → Bool) × (Fin p → Bool) where
  toFun w := (w ⟨2 * p, by omega⟩, fun j ↦ w ⟨j.1 + p, by omega⟩, fun j ↦ w ⟨j.1, by omega⟩)
  invFun t := fun i ↦
    if h₀ : i.1 < p then t.2.2 ⟨i.1, h₀⟩
    else if h₁ : i.1 < 2 * p then t.2.1 ⟨i.1 - p, by omega⟩
    else t.1
  left_inv w := by
    ext i
    dsimp only
    split_ifs with h₀ h₁
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  right_inv := by
    rintro ⟨ε, x, y⟩
    refine Prod.ext ?_ (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
    · have h₀ : ¬ (2 * p < p) := by omega
      simp [h₀]
    · have h₀ : ¬ (j.1 + p < p) := by omega
      have h₁ : j.1 + p < 2 * p := by omega
      simp [h₀, h₁]
    · simp [j.2]

@[simp]
theorem splitOddDimEquiv_procedure2Vector {p : ℕ} (a s : Fin p → Bool) :
    splitOddDimEquiv p (procedure2Vector a s) = (wordParity a, a, condComplement a s) := by
  refine Prod.ext (procedure2Vector_msb a s) (Prod.ext ?_ ?_)
  · ext j; exact procedure2Vector_mid a s j
  · ext j; exact procedure2Vector_low a s j

/-- Hamming distance in `Fin (2 * p + 1) → Bool` decomposes additively across the three components
of `splitOddDimEquiv p`. -/
theorem hammingDist_eq_add_of_splitOddDimEquiv {p : ℕ} (w₁ w₂ : Fin (2 * p + 1) → Bool) :
    hammingDist w₁ w₂ =
      (if (splitOddDimEquiv p w₁).1 ≠ (splitOddDimEquiv p w₂).1 then 1 else 0) +
        hammingDist (splitOddDimEquiv p w₁).2.1 (splitOddDimEquiv p w₂).2.1 +
        hammingDist (splitOddDimEquiv p w₁).2.2 (splitOddDimEquiv p w₂).2.2 := by
  let g : ℕ → ℕ := fun k ↦
    if h : k < 2 * p + 1 then (if w₁ ⟨k, h⟩ ≠ w₂ ⟨k, h⟩ then 1 else 0) else 0
  have hg : ∀ (k : ℕ) (hk : k < 2 * p + 1),
      g k = if w₁ ⟨k, hk⟩ ≠ w₂ ⟨k, hk⟩ then 1 else 0 :=
    fun k hk ↦ by dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hk)]
  have htotal : hammingDist w₁ w₂ = ∑ k ∈ Finset.range (2 * p + 1), g k := by
    rw [hammingDist, Finset.card_filter, ← Fin.sum_univ_eq_sum_range g (2 * p + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg i.1 i.2]
  have hlow :
      hammingDist (splitOddDimEquiv p w₁).2.2 (splitOddDimEquiv p w₂).2.2 =
        ∑ k ∈ Finset.range p, g k := by
    rw [hammingDist, Finset.card_filter, ← Fin.sum_univ_eq_sum_range g p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg j.1 (by omega)]
    rfl
  have hmid :
      hammingDist (splitOddDimEquiv p w₁).2.1 (splitOddDimEquiv p w₂).2.1 =
        ∑ k ∈ Finset.range p, g (p + k) := by
    rw [hammingDist, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ g (p + k)) p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 + p < 2 * p + 1 := by omega
    have hadd : p + j.1 = j.1 + p := Nat.add_comm p j.1
    rw [hadd, hg (j.1 + p) hj]
    rfl
  have hmsb :
      (if (splitOddDimEquiv p w₁).1 ≠ (splitOddDimEquiv p w₂).1 then 1 else 0) = g (2 * p) := by
    rw [hg (2 * p) (by omega)]
    rfl
  have hsum_2p :
      ∑ k ∈ Finset.range (2 * p), g k =
        (∑ k ∈ Finset.range p, g k) + ∑ k ∈ Finset.range p, g (p + k) := by
    have h2p_eq : 2 * p = p + p := by omega
    rw [h2p_eq, Finset.sum_range_add]
  rw [htotal, Finset.sum_range_succ, hsum_2p, ← hlow, ← hmid, ← hmsb]
  omega

/-- Hamming distance decomposition between two output vectors of `procedure2Vector`. -/
theorem hammingDist_procedure2Vector {p : ℕ} (a₁ s₁ a₂ s₂ : Fin p → Bool) :
    hammingDist (procedure2Vector a₁ s₁) (procedure2Vector a₂ s₂) =
      (if wordParity a₁ ≠ wordParity a₂ then 1 else 0) +
        hammingDist a₁ a₂ +
        hammingDist (condComplement a₁ s₁) (condComplement a₂ s₂) := by
  simpa [splitOddDimEquiv_procedure2Vector] using
    hammingDist_eq_add_of_splitOddDimEquiv (procedure2Vector a₁ s₁) (procedure2Vector a₂ s₂)

/-- The vector constructor `(a, s) ↦ procedure2Vector a s` is injective. -/
theorem procedure2Vector_injective (p : ℕ) :
    Function.Injective
      (fun pair : (Fin p → Bool) × (Fin p → Bool) ↦ procedure2Vector pair.1 pair.2) := by
  rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ hEq
  have hsplit := congrArg (splitOddDimEquiv p) hEq
  simp only [splitOddDimEquiv_procedure2Vector, Prod.mk.injEq] at hsplit
  obtain ⟨-, rfl, hcond⟩ := hsplit
  exact Prod.ext rfl (condComplement_injective_right a₁ hcond)

/-- Embedding `(Fin p → Bool) × (Fin p → Bool) ↪ (Fin (2 * p + 1) → Bool)` induced by
`procedure2Vector`. -/
def procedure2Embedding (p : ℕ) :
    (Fin p → Bool) × (Fin p → Bool) ↪ (Fin (2 * p + 1) → Bool) where
  toFun pair := procedure2Vector pair.1 pair.2
  inj' := procedure2Vector_injective p

@[simp]
lemma procedure2Embedding_apply {p : ℕ} (pair : (Fin p → Bool) × (Fin p → Bool)) :
    procedure2Embedding p pair = procedure2Vector pair.1 pair.2 := rfl

/-- Given a subset `S` of vertices of $Q_p$, constructs the subset of vertices of $Q_{2p+1}$
consisting of `procedure2Vector a s` for all `a : Fin p → Bool` and `s ∈ S`. -/
def procedure2 {p : ℕ} (S : Finset (Fin p → Bool)) : Finset (Fin (2 * p + 1) → Bool) :=
  (Finset.univ ×ˢ S).map (procedure2Embedding p)

lemma procedure2_def {p : ℕ} (S : Finset (Fin p → Bool)) :
    procedure2 S = (Finset.univ ×ˢ S).map (procedure2Embedding p) := rfl

@[simp, grind =]
theorem mem_procedure2 {p : ℕ} {S : Finset (Fin p → Bool)} {w : Fin (2 * p + 1) → Bool} :
    w ∈ procedure2 S ↔ ∃ a : Fin p → Bool, ∃ s ∈ S, procedure2Vector a s = w := by
  simp only [procedure2, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
    procedure2Embedding_apply, Prod.exists]

/-- Exact cardinality formula for the odd-dimension construction:
`#(procedure2 S) = 2 ^ p * #S`. -/
@[simp]
theorem card_procedure2 {p : ℕ} (S : Finset (Fin p → Bool)) :
    (procedure2 S).card = 2 ^ p * S.card := by
  simp [procedure2, Fintype.card_pi]

/-! ### 3. Independence, Domination, and Recursion Bound -/

/-- When the mask word `a` is identical, `procedure2Vector a s₁` and `procedure2Vector a s₂`
have the same Hamming distance as `s₁` and `s₂`. -/
@[simp]
theorem hammingDist_procedure2Vector_same_left {p : ℕ} (a s₁ s₂ : Fin p → Bool) :
    hammingDist (procedure2Vector a s₁) (procedure2Vector a s₂) = hammingDist s₁ s₂ := by
  rw [hammingDist_procedure2Vector]
  simp

/-- When `a₁ ≠ a₂` have the same parity bit, `procedure2Vector a₁ s₁` and `procedure2Vector a₂ s₂`
have Hamming distance at least `2`. -/
theorem two_le_hammingDist_procedure2Vector_of_ne_of_wordParity_eq {p : ℕ}
    {a₁ a₂ : Fin p → Bool} (s₁ s₂ : Fin p → Bool) (hne : a₁ ≠ a₂)
    (hpar : wordParity a₁ = wordParity a₂) :
    2 ≤ hammingDist (procedure2Vector a₁ s₁) (procedure2Vector a₂ s₂) := by
  rw [hammingDist_procedure2Vector]
  have ha : 2 ≤ hammingDist a₁ a₂ := two_le_hammingDist_of_ne_of_wordParity_eq hne hpar
  omega

/-- When `a₁` and `a₂` have distinct parity bits, `procedure2Vector a₁ s₁` and
`procedure2Vector a₂ s₂` have Hamming distance at least `2`. -/
theorem two_le_hammingDist_procedure2Vector_of_wordParity_ne {p : ℕ}
    {a₁ a₂ : Fin p → Bool} (s₁ s₂ : Fin p → Bool) (hpar : wordParity a₁ ≠ wordParity a₂) :
    2 ≤ hammingDist (procedure2Vector a₁ s₁) (procedure2Vector a₂ s₂) := by
  rw [hammingDist_procedure2Vector]
  have hne : a₁ ≠ a₂ := fun h ↦ hpar (congrArg wordParity h)
  have ha : 1 ≤ hammingDist a₁ a₂ := hammingDist_pos.mpr hne
  split_ifs
  omega

/-- If `S` is an independent set of $Q_p$, then `procedure2 S` is an independent set of
$Q_{2p+1}$. -/
theorem isIndepSet_procedure2 {p : ℕ} {S : Finset (Fin p → Bool)}
    (hS : (SimpleGraph.hypercubeGraph p).IsIndepSet (S : Set (Fin p → Bool))) :
    (SimpleGraph.hypercubeGraph (2 * p + 1)).IsIndepSet
      ((procedure2 S : Finset (Fin (2 * p + 1) → Bool)) : Set (Fin (2 * p + 1) → Bool)) := by
  intro w₁ hw₁ w₂ hw₂ hne hadj
  rw [Finset.mem_coe, mem_procedure2] at hw₁ hw₂
  obtain ⟨a₁, s₁, hs₁, rfl⟩ := hw₁
  obtain ⟨a₂, s₂, hs₂, rfl⟩ := hw₂
  have hdist1 : hammingDist (procedure2Vector a₁ s₁) (procedure2Vector a₂ s₂) = 1 :=
    SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj
  by_cases ha : a₁ = a₂
  · subst ha
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (procedure2Vector a₁) h)
    rw [hammingDist_procedure2Vector_same_left] at hdist1
    exact hS hs₁ hs₂ hs_ne (SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hdist1)
  · by_cases hpar : wordParity a₁ = wordParity a₂
    · have hge2 := two_le_hammingDist_procedure2Vector_of_ne_of_wordParity_eq s₁ s₂ ha hpar
      omega
    · have hge2 := two_le_hammingDist_procedure2Vector_of_wordParity_ne s₁ s₂ hpar
      omega

/-- If `S` is a dominating set of $Q_p$, then `procedure2 S` is a dominating set of $Q_{2p+1}$. -/
theorem isDominatingSet_procedure2 {p : ℕ} {S : Finset (Fin p → Bool)}
    (hS : (SimpleGraph.hypercubeGraph p).IsDominatingSet (S : Set (Fin p → Bool))) :
    (SimpleGraph.hypercubeGraph (2 * p + 1)).IsDominatingSet
      ((procedure2 S : Finset (Fin (2 * p + 1) → Bool)) : Set (Fin (2 * p + 1) → Bool)) := by
  intro w hw
  rw [Finset.mem_coe, mem_procedure2] at hw
  let ε : Bool := (splitOddDimEquiv p w).1
  let x : Fin p → Bool := (splitOddDimEquiv p w).2.1
  let y : Fin p → Bool := (splitOddDimEquiv p w).2.2
  let z : Fin p → Bool := condComplement x y
  have hy : condComplement x z = y := condComplement_cancel_left x y
  by_cases hz : z ∈ S
  · by_cases hpar : ε = wordParity x
    · exfalso
      apply hw
      refine ⟨x, z, hz, (splitOddDimEquiv p).injective ?_⟩
      rw [splitOddDimEquiv_procedure2Vector, hy, ← hpar]
    · refine ⟨procedure2Vector x z, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_procedure2]
        exact ⟨x, z, hz, rfl⟩
      · rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
          hammingDist_eq_add_of_splitOddDimEquiv, splitOddDimEquiv_procedure2Vector]
        change (if ε ≠ wordParity x then 1 else 0) +
          hammingDist x x + hammingDist y (condComplement x z) = 1
        rw [hy, hammingDist_self, hammingDist_self]
        split_ifs with hne
        · rfl
        · exact (hne hpar).elim
  · obtain ⟨s, hsS, hadj_zs⟩ := hS z hz
    rw [Finset.mem_coe] at hsS
    by_cases hpar : ε = wordParity x
    · refine ⟨procedure2Vector x s, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_procedure2]
        exact ⟨x, s, hsS, rfl⟩
      · have hdist_zs : hammingDist z s = 1 :=
          SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj_zs
        rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
          hammingDist_eq_add_of_splitOddDimEquiv, splitOddDimEquiv_procedure2Vector]
        change (if ε ≠ wordParity x then 1 else 0) +
          hammingDist x x + hammingDist y (condComplement x s) = 1
        rw [hammingDist_self, ← hy, hammingDist_condComplement_left, hdist_zs]
        split_ifs with hne
        · exact absurd hpar hne
        · rfl
    · obtain ⟨j, hzj⟩ :=
        SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj_zs.symm
      let a : Fin p → Bool := Function.update x j (!x j)
      refine ⟨procedure2Vector a s, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_procedure2]
        exact ⟨a, s, hsS, rfl⟩
      · have hpar_a : ε = wordParity a := by
          dsimp [a]
          rw [wordParity_update_not]
          revert hpar
          generalize ε = b₁
          generalize wordParity x = b₂
          cases b₁ <;> cases b₂ <;> decide
        have hdist_xa : hammingDist x a = 1 :=
          SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp
            (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩)
        have hcond_as : condComplement a s = y := by
          dsimp [a]
          rw [condComplement_update_not_left, ← condComplement_update_not_right, ← hzj, hy]
        rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
          hammingDist_eq_add_of_splitOddDimEquiv, splitOddDimEquiv_procedure2Vector]
        change (if ε ≠ wordParity a then 1 else 0) +
          hammingDist x a + hammingDist y (condComplement a s) = 1
        rw [hdist_xa, hcond_as, hammingDist_self]
        split_ifs with hne
        · exact absurd hpar_a hne
        · rfl

/-- If `S` is an independent dominating set of $Q_p$, then `procedure2 S` is an independent
dominating set of $Q_{2p+1}$. -/
theorem isIndepDominatingSet_procedure2 {p : ℕ} {S : Finset (Fin p → Bool)}
    (hS : (SimpleGraph.hypercubeGraph p).IsIndepDominatingSet (S : Set (Fin p → Bool))) :
    (SimpleGraph.hypercubeGraph (2 * p + 1)).IsIndepDominatingSet
      ((procedure2 S : Finset (Fin (2 * p + 1) → Bool)) : Set (Fin (2 * p + 1) → Bool)) :=
  ⟨isIndepSet_procedure2 hS.isIndepSet, isDominatingSet_procedure2 hS.isDominatingSet⟩

/-- Odd-dimension recursive upper bound on the independent domination number of hypercubes:
$i_{\mathrm{dom}}(Q_{2p+1}) \le 2^p \, i_{\mathrm{dom}}(Q_p)$. -/
theorem indepDominationNumber_hypercubeGraph_two_mul_add_one_le (p : ℕ) :
    (SimpleGraph.hypercubeGraph (2 * p + 1)).indepDominationNumber ≤
      2 ^ p * (SimpleGraph.hypercubeGraph p).indepDominationNumber := by
  obtain ⟨S, hS, hcard⟩ :=
    (SimpleGraph.hypercubeGraph p).exists_isIndepDominatingSet_card_eq_indepDominationNumber
  have hS' := isIndepDominatingSet_procedure2 hS
  exact ((SimpleGraph.hypercubeGraph (2 * p + 1)).indepDominationNumber_le_of_isIndepDominatingSet
    hS').trans_eq (by rw [card_procedure2, hcard])

/-! ### 4. Exact Independent Domination Number for $n = 2^k - 1$ -/

/-- For every `k : ℕ`, `k ≤ 2 ^ k - 1`. -/
theorem le_two_pow_sub_one (k : ℕ) : k ≤ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- For `0 < k`, doubling `2 ^ k - 1` and adding `1` yields `2 ^ (k + 1) - 1`. -/
theorem two_mul_pow_two_sub_one_add_one {k : ℕ} (hk : 0 < k) :
    2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
  omega

/-- Constructive existence of an independent dominating set of cardinality `2 ^ ((2 ^ k - 1) - k)`
in $Q_{2^k - 1}$ for every `0 < k`, obtained by iterating `procedure2` from $Q_1$. -/
theorem exists_isIndepDominatingSet_pow_two_sub_one {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset (Fin (2 ^ k - 1) → Bool),
      (SimpleGraph.hypercubeGraph (2 ^ k - 1)).IsIndepDominatingSet
        (S : Set (Fin (2 ^ k - 1) → Bool)) ∧
      S.card = 2 ^ ((2 ^ k - 1) - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
    refine ⟨{fun _ : Fin 1 ↦ false}, ?_, by decide⟩
    decide
  | succ m ih =>
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    obtain ⟨S, hS, hcard⟩ := ih hm_pos
    let S' : Finset (Fin (2 * (2 ^ (m + 1) - 1) + 1) → Bool) := procedure2 S
    have hS' :
        (SimpleGraph.hypercubeGraph (2 * (2 ^ (m + 1) - 1) + 1)).IsIndepDominatingSet
          (S' : Set (Fin (2 * (2 ^ (m + 1) - 1) + 1) → Bool)) :=
      isIndepDominatingSet_procedure2 hS
    have hcard' : S'.card = 2 ^ ((2 * (2 ^ (m + 1) - 1) + 1) - (m + 1 + 1)) := by
      dsimp [S']
      rw [card_procedure2, hcard, ← pow_add]
      congr 1
      have hle : m + 1 ≤ 2 ^ (m + 1) - 1 := le_two_pow_sub_one (m + 1)
      omega
    have hdim : 2 * (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 1 + 1) - 1 :=
      two_mul_pow_two_sub_one_add_one hm_pos
    exact hdim ▸ ⟨S', hS', hcard'⟩

/-- For every `0 < k`, the independent domination number of $Q_{2^k - 1}$ is exactly
`2 ^ ((2 ^ k - 1) - k)`. -/
theorem indepDominationNumber_hypercubeGraph_pow_two_sub_one {k : ℕ} (hk : 0 < k) :
    (SimpleGraph.hypercubeGraph (2 ^ k - 1)).indepDominationNumber =
      2 ^ ((2 ^ k - 1) - k) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_pow_two_sub_one hk
    exact ((SimpleGraph.hypercubeGraph (2 ^ k - 1)).indepDominationNumber_le_of_isIndepDominatingSet
      hS).trans_eq hcard
  · have hberge :=
      (SimpleGraph.hypercubeGraph (2 ^ k - 1)).card_le_indepDominationNumber_mul_one_add_maxDegree
    rw [SimpleGraph.maxDegree_hypercubeGraph] at hberge
    have hcard_V : Fintype.card (Fin (2 ^ k - 1) → Bool) = 2 ^ (2 ^ k - 1) := by
      simp [Fintype.card_pi]
    have hdeg : 1 + (2 ^ k - 1) = 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [hcard_V, hdeg] at hberge
    have hpow_split : 2 ^ (2 ^ k - 1) = 2 ^ ((2 ^ k - 1) - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_two_pow_sub_one k)]
    rw [hpow_split] at hberge
    exact Nat.le_of_mul_le_mul_right hberge (by positivity)

/-- Exact independent domination number of $Q_n$ for $n = 2^k - 1$ with $k > 0$:
$\alpha_n = 2^{n - k}$. -/
theorem indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one {n k : ℕ}
    (hk : 0 < k) (hn : n = 2 ^ k - 1) :
    (SimpleGraph.hypercubeGraph n).indepDominationNumber = 2 ^ (n - k) := by
  subst hn
  exact indepDominationNumber_hypercubeGraph_pow_two_sub_one hk

/-! ### 5. Concrete Sets and Vector Constructions from Example 1, Table 1, and Figure 1 -/

/-- The input independent dominating set $S_3 = \{000, 111\}$ of $Q_3$ consisting of the all-zero
and all-one words. -/
def table1Set3 : Finset (Fin 3 → Bool) :=
  {fun _ ↦ false, fun _ ↦ true}

/-- The input independent dominating set $S_3 = \{010, 101\}$ of $Q_3$ consisting of alternating
antipodal 3-bit words. -/
def figure1Set3 : Finset (Fin 3 → Bool) :=
  {![false, true, false], ![true, false, true]}

@[simp]
theorem card_table1Set3 : table1Set3.card = 2 := by decide

@[simp]
theorem card_figure1Set3 : figure1Set3.card = 2 := by decide

/-- `table1Set3` ($\{000, 111\}$) is an independent dominating set of $Q_3$. -/
theorem isIndepDominatingSet_table1Set3 :
    (SimpleGraph.hypercubeGraph 3).IsIndepDominatingSet
      (table1Set3 : Set (Fin 3 → Bool)) := by
  decide

/-- `figure1Set3` ($\{010, 101\}$) is an independent dominating set of $Q_3$. -/
theorem isIndepDominatingSet_figure1Set3 :
    (SimpleGraph.hypercubeGraph 3).IsIndepDominatingSet
      (figure1Set3 : Set (Fin 3 → Bool)) := by
  decide

/-- The 7-dimensional hypercube $Q_7$ has independent domination number $16$. -/
theorem indepDominationNumber_hypercubeGraph_seven :
    (SimpleGraph.hypercubeGraph 7).indepDominationNumber = 16 :=
  indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one (k := 3) (by decide) rfl

/-- The 16-element set `procedure2 table1Set3` is a minimum independent dominating set of $Q_7$. -/
theorem isIndepDominatingSet_procedure2_table1Set3 :
    (SimpleGraph.hypercubeGraph 7).IsIndepDominatingSet
      ((procedure2 table1Set3 : Finset (Fin 7 → Bool)) : Set (Fin 7 → Bool)) ∧
    (procedure2 table1Set3).card = 16 ∧
    (procedure2 table1Set3).card = (SimpleGraph.hypercubeGraph 7).indepDominationNumber := by
  refine ⟨isIndepDominatingSet_procedure2 isIndepDominatingSet_table1Set3, ?_, ?_⟩
  · rw [card_procedure2, card_table1Set3]; rfl
  · rw [card_procedure2, card_table1Set3, indepDominationNumber_hypercubeGraph_seven]; rfl

/-- The 16-element set `procedure2 figure1Set3` is a minimum independent dominating set of $Q_7$. -/
theorem isIndepDominatingSet_procedure2_figure1Set3 :
    (SimpleGraph.hypercubeGraph 7).IsIndepDominatingSet
      ((procedure2 figure1Set3 : Finset (Fin 7 → Bool)) : Set (Fin 7 → Bool)) ∧
    (procedure2 figure1Set3).card = 16 ∧
    (procedure2 figure1Set3).card = (SimpleGraph.hypercubeGraph 7).indepDominationNumber := by
  refine ⟨isIndepDominatingSet_procedure2 isIndepDominatingSet_figure1Set3, ?_, ?_⟩
  · rw [card_procedure2, card_figure1Set3]; rfl
  · rw [card_procedure2, card_figure1Set3, indepDominationNumber_hypercubeGraph_seven]; rfl

/-- Concrete verification of the 7-bit vector construction for $p = 3$, mask
$A^6 = a^6_2 a^6_1 a^6_0 = 110$ (`![false, true, true]` in LSB-first indexing $j = 0, 1, 2$), and
input codeword $s^3_1 = b^1_2 b^1_1 b^1_0 = 010$ (`![false, true, false]`): the parity bit is
$c_6 = 0$, the conditionally complemented low block is $c_2 c_1 c_0 = 100$
(`![false, false, true]`), and the resulting 7-bit output vector $c_6 c_5 c_4 c_3 c_2 c_1 c_0 =
0110100$ is `![false, false, true, false, true, true, false]`. -/
theorem figure1_vector_example :
    wordParity (![false, true, true] : Fin 3 → Bool) = false ∧
    condComplement (![false, true, true] : Fin 3 → Bool) (![false, true, false] : Fin 3 → Bool) =
      ![false, false, true] ∧
    procedure2Vector (![false, true, true] : Fin 3 → Bool) (![false, true, false] : Fin 3 → Bool) =
      ![false, false, true, false, true, true, false] := by
  decide

end Papers.arxiv_2205_06671
