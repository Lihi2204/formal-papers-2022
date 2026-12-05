module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Core Definitions for Factorials and Legendre's Three-Square Theorem

This module formalizes the foundational sets, counting functions, binary-window invariants,
parity triples, and gap/run predicates from Sections 1–3 and 5 of Rob Burns, *Factorials and
Legendre's three-square theorem: II* (`arXiv:2203.16469`).

## Main declarations

- `Papers.arxiv_2203_16469.S`, `Papers.arxiv_2203_16469.SBar`,
  `Papers.arxiv_2203_16469.sCount`, `Papers.arxiv_2203_16469.sbarCount`,
  `Papers.arxiv_2203_16469.sbarIntervalCount`:
  the sets $S$ and $\bar{S}$ of natural numbers whose factorial is or is not a sum of three
  squares, together with their counting functions on $[1, n]$ and $(m, n]$.
- `Papers.arxiv_2203_16469.gamma`, `Papers.arxiv_2203_16469.bitWindow3`,
  `Papers.arxiv_2203_16469.alpha3`, `Papers.arxiv_2203_16469.alpha5`:
  the $2$-adic valuation $\gamma(n) = v_2(n!)$ and the counts $\alpha_3(n), \alpha_5(n)$ of
  $3$-bit binary windows in $\{3, 4\}$ and $\{5, 6\}$, together with their binary recurrence
  identities.
- `Papers.arxiv_2203_16469.Theta`, `Papers.arxiv_2203_16469.Theta1`,
  `Papers.arxiv_2203_16469.Theta2`, `Papers.arxiv_2203_16469.Theta3`,
  `Papers.arxiv_2203_16469.sbarTriple`, `Papers.arxiv_2203_16469.sbarTripleCount`,
  `Papers.arxiv_2203_16469.sbarTripleIntervalCount`:
  the parity triple $\Theta(n) = (\gamma(n) \bmod 2, \alpha_3(n) \bmod 2, \alpha_5(n) \bmod 2)$
  and the fiber counting functions $\bar{S}_{(x,y,z)}(n)$ and $\bar{S}_{(x,y,z)}(m, n)$.
- `Papers.arxiv_2203_16469.IsGap`, `Papers.arxiv_2203_16469.IsRun`,
  `Papers.arxiv_2203_16469.isRun_sbar_iff_isGap_s`,
  `Papers.arxiv_2203_16469.isGap_sbar_succ_iff_exists_pos_run_s`:
  gap and run predicates on subsets of $\mathbb{N}$ and the exact duality between gaps in $S$
  and runs in $\bar{S}$.

## Source correspondence

- `factorial-Part2.tex`:
  - : `S`, `SBar`, `sCount`, `sbarCount`, `sbarIntervalCount`.
  - , , , :
    `gamma`, `bitWindow3`, `alpha3`, `alpha5`, `Theta`, `Theta1`, `Theta2`, `Theta3`.
  - : `IsGap`, `IsRun`, `isRun_sbar_iff_isGap_s`,
    `isGap_sbar_succ_iff_exists_pos_run_s`.
  - : `sbarTriple`, `sbarTripleCount`, `sbarTripleIntervalCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Sets and counting functions for factorials as sums of three squares -/

section FactorialSets

/-- The set $S = \{n \in \mathbb{N} \mid n! \text{ is a sum of three squares}\}$. -/
def S : Set ℕ :=
  {n | (n.factorial).IsSumThreeSquares}

/-- Defining formula for `S`. -/
theorem S_def : S = {n | (n.factorial).IsSumThreeSquares} := by
  rfl

/-- Membership characterization for `S`. -/
@[simp, grind =]
theorem mem_S_iff {n : ℕ} : n ∈ S ↔ (n.factorial).IsSumThreeSquares := by
  rfl

/-- The set $\bar{S} = \{n \in \mathbb{N} \mid n! \text{ is not a sum of three squares}\}$. -/
def SBar : Set ℕ :=
  {n | ¬ (n.factorial).IsSumThreeSquares}

/-- Defining formula for `SBar`. -/
theorem SBar_def : SBar = {n | ¬ (n.factorial).IsSumThreeSquares} := by
  rfl

/-- Membership characterization for `SBar`. -/
@[simp, grind =]
theorem mem_SBar_iff {n : ℕ} : n ∈ SBar ↔ ¬ (n.factorial).IsSumThreeSquares := by
  rfl

/-- Membership in `SBar` is the negation of membership in `S`. -/
theorem mem_SBar_iff_not_mem_S {n : ℕ} : n ∈ SBar ↔ n ∉ S := by
  rfl

/-- `SBar` is the set complement of `S` in `ℕ`. -/
theorem SBar_eq_compl : SBar = Sᶜ := by
  rfl

/-- `0` belongs to `S` since `0! = 1` is a sum of three squares. -/
theorem zero_mem_S : 0 ∈ S :=
  Nat.isSumThreeSquares_one

/-- `0` does not belong to `SBar`. -/
theorem zero_notMem_SBar : 0 ∉ SBar :=
  not_not.mpr zero_mem_S

private lemma isThreeSquareExceptional_iff_bounded (m : ℕ) :
    m.IsThreeSquareExceptional ↔
      ∃ k < m + 1, ∃ l < m + 1, m = 4 ^ k * (8 * l + 7) := by
  rw [Nat.isThreeSquareExceptional_iff]
  refine ⟨?_, fun ⟨k, _, l, _, h⟩ ↦ ⟨k, l, h⟩⟩
  rintro ⟨k, l, rfl⟩
  have h1 : k < 4 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
  have h2 : 4 ^ k ≤ 4 ^ k * (8 * l + 7) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have h4 : 8 * l + 7 ≤ 4 ^ k * (8 * l + 7) := Nat.le_mul_of_pos_left _ h3
  exact ⟨k, by omega, l, by omega, rfl⟩

/-- Decidability of membership in `S`. -/
instance instDecidablePredMemS : DecidablePred (· ∈ S) := fun n ↦
  decidable_of_iff'
    (¬ ∃ k < n.factorial + 1, ∃ l < n.factorial + 1, n.factorial = 4 ^ k * (8 * l + 7))
    (by
      dsimp only
      rw [mem_S_iff, Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional,
        isThreeSquareExceptional_iff_bounded])

/-- Decidability of membership in `SBar`. -/
instance instDecidablePredMemSBar : DecidablePred (· ∈ SBar) := fun n ↦
  decidable_of_iff' (n ∉ S) mem_SBar_iff_not_mem_S

/-- The counting function $S(n) = \#(S \cap [1, n])$. -/
def sCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (· ∈ S)).card

/-- Defining formula for `sCount`. -/
theorem sCount_def (n : ℕ) : sCount n = ((Finset.Icc 1 n).filter (· ∈ S)).card := by
  rfl

/-- Value of `sCount` at `0`. -/
@[simp, grind =]
theorem sCount_zero : sCount 0 = 0 := by
  simp [sCount_def]

/-- The counting function $\bar{S}(n) = \#(\bar{S} \cap [1, n])$. -/
def sbarCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (· ∈ SBar)).card

/-- Defining formula for `sbarCount`. -/
theorem sbarCount_def (n : ℕ) : sbarCount n = ((Finset.Icc 1 n).filter (· ∈ SBar)).card := by
  rfl

/-- Value of `sbarCount` at `0`. -/
@[simp, grind =]
theorem sbarCount_zero : sbarCount 0 = 0 := by
  simp [sbarCount_def]

/-- Partition identity $S(n) + \bar{S}(n) = n$ for all $n \in \mathbb{N}$. -/
theorem sCount_add_sbarCount (n : ℕ) : sCount n + sbarCount n = n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (p := (· ∈ S))
  have hfilt : (Finset.Icc 1 n).filter (fun a ↦ a ∉ S) = (Finset.Icc 1 n).filter (· ∈ SBar) := by
    refine Finset.filter_congr fun a _ ↦ ?_
    exact mem_SBar_iff_not_mem_S.symm
  rw [hfilt] at h
  simpa [sCount_def, sbarCount_def, Nat.card_Icc] using h

/-- The half-open interval counting function $\bar{S}(m, n) = \#(\bar{S} \cap (m, n])$. -/
def sbarIntervalCount (m n : ℕ) : ℕ :=
  ((Finset.Ioc m n).filter (· ∈ SBar)).card

/-- Defining formula for `sbarIntervalCount`. -/
theorem sbarIntervalCount_def (m n : ℕ) :
    sbarIntervalCount m n = ((Finset.Ioc m n).filter (· ∈ SBar)).card := by
  rfl

private lemma finset_Ioc_zero_eq_Icc_one (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- On `(0, n]`, `sbarIntervalCount 0 n` coincides with `sbarCount n`. -/
@[simp, grind =]
theorem sbarIntervalCount_zero (n : ℕ) : sbarIntervalCount 0 n = sbarCount n := by
  rw [sbarIntervalCount_def, sbarCount_def, finset_Ioc_zero_eq_Icc_one]

/-- Additivity of `sbarIntervalCount` across consecutive intervals `(a, b]` and `(b, c]`. -/
theorem sbarIntervalCount_add_sbarIntervalCount {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sbarIntervalCount a b + sbarIntervalCount b c = sbarIntervalCount a c := by
  rw [sbarIntervalCount_def, sbarIntervalCount_def, sbarIntervalCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc hab hbc]
  · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

/-- For $m \le n$, $\bar{S}(m, n) = \bar{S}(n) - \bar{S}(m)$. -/
theorem sbarIntervalCount_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    sbarIntervalCount m n = sbarCount n - sbarCount m := by
  have h := sbarIntervalCount_add_sbarIntervalCount (Nat.zero_le m) hmn
  rw [sbarIntervalCount_zero, sbarIntervalCount_zero] at h
  omega

end FactorialSets

/-! ### 2-adic valuation of $n!$ and binary-window counts $\alpha_3, \alpha_5$ -/

section BinaryWindows

/-- The $2$-adic valuation $\gamma(n) = v_2(n!)$, the highest power of $2$ dividing $n!$. -/
def gamma (n : ℕ) : ℕ :=
  padicValNat 2 n.factorial

/-- Defining formula for `gamma`. -/
theorem gamma_def (n : ℕ) : gamma n = padicValNat 2 n.factorial := by
  rfl

/-- `gamma 0 = 0`. -/
@[simp, grind =]
theorem gamma_zero : gamma 0 = 0 := by
  rw [gamma_def, Nat.factorial_zero, Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv,
    Nat.maxPowDvdDiv_one_right]

/-- `gamma 1 = 0`. -/
@[simp, grind =]
theorem gamma_one : gamma 1 = 0 := by
  rw [gamma_def, Nat.factorial_one, Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv,
    Nat.maxPowDvdDiv_one_right]

/-- Recursive formula $\gamma(2m) = m + \gamma(m)$. -/
theorem gamma_two_mul (m : ℕ) : gamma (2 * m) = m + gamma m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [gamma_def, gamma_def, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_factorial_mul m, Nat.add_comm]

/-- Recursive formula $\gamma(2m + 1) = m + \gamma(m)$. -/
theorem gamma_two_mul_add_one (m : ℕ) : gamma (2 * m + 1) = m + gamma m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : padicValNat 2 (2 * m + 1).factorial = padicValNat 2 (2 * m).factorial := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    exact multiplicity_factorial_mul_add m (by decide : 1 < 2)
  rw [gamma_def, h1, ← gamma_def, gamma_two_mul]

/-- General binary step $\gamma(n) = n / 2 + \gamma(n / 2)$. -/
theorem gamma_eq_div_two_add (n : ℕ) : gamma n = n / 2 + gamma (n / 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2, gamma_two_mul, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  · rw [gamma_two_mul_add_one]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]

/-- Legendre's summation formula $\gamma(n) = \sum_{i \in [1, b)} \lfloor n / 2^i \rfloor$ for
`Nat.log 2 n < b`. -/
theorem gamma_eq_sum_Ico {n b : ℕ} (hnb : Nat.log 2 n < b) :
    gamma n = ∑ i ∈ Finset.Ico 1 b, n / 2 ^ i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [gamma_def, Nat.padicValNat_def]
  exact multiplicity_factorial hnb

/-- Legendre's digit-sum identity $\gamma(n) = n - s_2(n)$. -/
theorem gamma_eq_sub_digits_sum (n : ℕ) : gamma n = n - (Nat.digits 2 n).sum := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  rw [gamma_def, Nat.padicValNat_def]
  simpa using h

/-- Exact additivity $\gamma(t \cdot 2^k + i) = \gamma(i) + \gamma(t \cdot 2^k)$ for
$i < 2^k$. -/
theorem gamma_mul_two_pow_add (t : ℕ) :
    ∀ k i : ℕ, i < 2 ^ k → gamma (t * 2 ^ k + i) = gamma i + gamma (t * 2 ^ k)
  | 0, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      simp
  | k + 1, i, hi => by
      have hpow : t * 2 ^ (k + 1) = 2 * (t * 2 ^ k) := by ring
      have hhalf : i / 2 < 2 ^ k := by
        rw [pow_succ'] at hi
        omega
      have hdiv1 : (t * 2 ^ (k + 1) + i) / 2 = t * 2 ^ k + i / 2 := by
        rw [hpow, Nat.mul_add_div (by decide : 0 < 2)]
      have hdiv2 : (t * 2 ^ (k + 1)) / 2 = t * 2 ^ k := by
        rw [hpow, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [gamma_eq_div_two_add (t * 2 ^ (k + 1) + i), hdiv1,
        gamma_eq_div_two_add i, gamma_eq_div_two_add (t * 2 ^ (k + 1)), hdiv2,
        gamma_mul_two_pow_add t k (i / 2) hhalf]
      omega

/-- Exact formula $\gamma(t \cdot 2^k) = t \cdot (2^k - 1) + \gamma(t)$. -/
theorem gamma_mul_two_pow (t : ℕ) : ∀ k : ℕ, gamma (t * 2 ^ k) = t * (2 ^ k - 1) + gamma t
  | 0 => by simp
  | k + 1 => by
      have hmul : t * 2 ^ (k + 1) = 2 * (t * 2 ^ k) := by ring
      rw [hmul, gamma_two_mul, gamma_mul_two_pow t k]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      zify [h1, h2]
      linarith

/-- The $3$-bit binary window $\sum_{i=k}^{k+2} a_i 2^{i-k}$ starting at bit position $k$ of $n$,
where $a_i = (n / 2^i) \bmod 2$ is the $i$-th binary digit of $n$. -/
def bitWindow3 (n k : ℕ) : ℕ :=
  (n / 2 ^ k) % 2 + 2 * ((n / 2 ^ (k + 1)) % 2) + 4 * ((n / 2 ^ (k + 2)) % 2)

/-- Defining formula for `bitWindow3`. -/
theorem bitWindow3_def (n k : ℕ) :
    bitWindow3 n k =
      (n / 2 ^ k) % 2 + 2 * ((n / 2 ^ (k + 1)) % 2) + 4 * ((n / 2 ^ (k + 2)) % 2) := by
  rfl

/-- The $3$-bit binary window at position $k$ equals $\lfloor n / 2^k \rfloor \bmod 8$. -/
theorem bitWindow3_eq_div_mod_eight (n k : ℕ) : bitWindow3 n k = (n / 2 ^ k) % 8 := by
  have h1 : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : n / 2 ^ (k + 2) = ((n / 2 ^ k) / 2) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, h1]
  rw [bitWindow3_def, h1, h2]
  omega

/-- Shifting `bitWindow3` at `k + 1` halves `n`. -/
@[simp, grind =]
theorem bitWindow3_succ (n k : ℕ) : bitWindow3 n (k + 1) = bitWindow3 (n / 2) k := by
  rw [bitWindow3_eq_div_mod_eight, bitWindow3_eq_div_mod_eight, pow_succ',
    ← Nat.div_div_eq_div_mul]

/-- At $k = 0$, `bitWindow3 n 0 = n % 8`. -/
@[simp, grind =]
theorem bitWindow3_zero (n : ℕ) : bitWindow3 n 0 = n % 8 := by
  simp [bitWindow3_eq_div_mod_eight]

/-- For $n < 2^k$, `bitWindow3 n k = 0`. -/
theorem bitWindow3_eq_zero_of_lt {n k : ℕ} (hnk : n < 2 ^ k) : bitWindow3 n k = 0 := by
  rw [bitWindow3_eq_div_mod_eight, Nat.div_eq_of_lt hnk]

/-- The count $\alpha_3(n) = \#\{k \ge 0 \mid \sum_{i=k}^{k+2} a_i 2^{i-k} \in \{3, 4\}\}$. -/
def alpha3 (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k ↦ bitWindow3 n k = 3 ∨ bitWindow3 n k = 4)).card

/-- Defining formula for `alpha3`. -/
theorem alpha3_def (n : ℕ) :
    alpha3 n =
      ((Finset.range (n + 1)).filter (fun k ↦ bitWindow3 n k = 3 ∨ bitWindow3 n k = 4)).card := by
  rfl

/-- The count $\alpha_5(n) = \#\{k \ge 0 \mid \sum_{i=k}^{k+2} a_i 2^{i-k} \in \{5, 6\}\}$. -/
def alpha5 (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k ↦ bitWindow3 n k = 5 ∨ bitWindow3 n k = 6)).card

/-- Defining formula for `alpha5`. -/
theorem alpha5_def (n : ℕ) :
    alpha5 n =
      ((Finset.range (n + 1)).filter (fun k ↦ bitWindow3 n k = 5 ∨ bitWindow3 n k = 6)).card := by
  rfl

private lemma card_filter_range_eq_of_zero_above {P : ℕ → Prop} [DecidablePred P]
    {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (hP : ∀ k, B₁ ≤ k → ¬ P k) :
    ((Finset.range B₁).filter P).card = ((Finset.range B₂).filter P).card := by
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hk, hp⟩ ↦ ⟨lt_of_lt_of_le hk hB, hp⟩, fun ⟨hk, hp⟩ ↦ ⟨?_, hp⟩⟩
  by_contra hge
  exact hP k (Nat.not_lt.mp hge) hp

/-- Any truncation bound $B$ with $n < 2^B$ computes `alpha3 n`. -/
theorem alpha3_eq_card_range_of_lt {n B : ℕ} (hnB : n < 2 ^ B) :
    alpha3 n =
      ((Finset.range B).filter (fun k ↦ bitWindow3 n k = 3 ∨ bitWindow3 n k = 4)).card := by
  have h1 : ∀ k, n + 1 ≤ k → ¬ (bitWindow3 n k = 3 ∨ bitWindow3 n k = 4) := by
    intro k hk
    have hlt : n < 2 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [bitWindow3_eq_zero_of_lt hlt]
    decide
  have h2 : ∀ k, B ≤ k → ¬ (bitWindow3 n k = 3 ∨ bitWindow3 n k = 4) := by
    intro k hk
    have hlt : n < 2 ^ k := lt_of_lt_of_le hnB (Nat.pow_le_pow_right (by decide) hk)
    rw [bitWindow3_eq_zero_of_lt hlt]
    decide
  rw [alpha3_def, card_filter_range_eq_of_zero_above (Nat.le_max_left (n + 1) B) h1,
    card_filter_range_eq_of_zero_above (Nat.le_max_right (n + 1) B) h2]

/-- Any truncation bound $B$ with $n < 2^B$ computes `alpha5 n`. -/
theorem alpha5_eq_card_range_of_lt {n B : ℕ} (hnB : n < 2 ^ B) :
    alpha5 n =
      ((Finset.range B).filter (fun k ↦ bitWindow3 n k = 5 ∨ bitWindow3 n k = 6)).card := by
  have h1 : ∀ k, n + 1 ≤ k → ¬ (bitWindow3 n k = 5 ∨ bitWindow3 n k = 6) := by
    intro k hk
    have hlt : n < 2 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [bitWindow3_eq_zero_of_lt hlt]
    decide
  have h2 : ∀ k, B ≤ k → ¬ (bitWindow3 n k = 5 ∨ bitWindow3 n k = 6) := by
    intro k hk
    have hlt : n < 2 ^ k := lt_of_lt_of_le hnB (Nat.pow_le_pow_right (by decide) hk)
    rw [bitWindow3_eq_zero_of_lt hlt]
    decide
  rw [alpha5_def, card_filter_range_eq_of_zero_above (Nat.le_max_left (n + 1) B) h1,
    card_filter_range_eq_of_zero_above (Nat.le_max_right (n + 1) B) h2]

/-- `alpha3 0 = 0`. -/
@[simp, grind =]
theorem alpha3_zero : alpha3 0 = 0 := by
  rw [alpha3_eq_card_range_of_lt (B := 0) (by decide)]
  simp

/-- `alpha5 0 = 0`. -/
@[simp, grind =]
theorem alpha5_zero : alpha5 0 = 0 := by
  rw [alpha5_eq_card_range_of_lt (B := 0) (by decide)]
  simp

private lemma card_filter_range_succ {P : ℕ → Prop} [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card =
      ((Finset.range n).filter (fun k ↦ P (k + 1))).card + if P 0 then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']

/-- Binary step recursion for `alpha3`. -/
theorem alpha3_eq_div_two_add (n : ℕ) :
    alpha3 n = alpha3 (n / 2) + if n % 8 = 3 ∨ n % 8 = 4 then 1 else 0 := by
  rw [alpha3_def, card_filter_range_succ, bitWindow3_zero]
  congr 1
  simp only [bitWindow3_succ]
  symm
  exact alpha3_eq_card_range_of_lt (n := n / 2) (B := n)
    (lt_of_le_of_lt (Nat.div_le_self n 2) Nat.lt_two_pow_self)

/-- Binary step recursion for `alpha5`. -/
theorem alpha5_eq_div_two_add (n : ℕ) :
    alpha5 n = alpha5 (n / 2) + if n % 8 = 5 ∨ n % 8 = 6 then 1 else 0 := by
  rw [alpha5_def, card_filter_range_succ, bitWindow3_zero]
  congr 1
  simp only [bitWindow3_succ]
  symm
  exact alpha5_eq_card_range_of_lt (n := n / 2) (B := n)
    (lt_of_le_of_lt (Nat.div_le_self n 2) Nat.lt_two_pow_self)

end BinaryWindows

/-! ### Parity triple $\Theta(n)$ and fiber counting functions $\bar{S}_{(x,y,z)}$ -/

section ParityTriple

/-- The parity triple $\Theta(n) = (\gamma(n) \bmod 2, \alpha_3(n) \bmod 2, \alpha_5(n) \bmod 2)$
valued in $(\mathbb{Z}/2\mathbb{Z})^3$. -/
def Theta (n : ℕ) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((gamma n : ZMod 2), (alpha3 n : ZMod 2), (alpha5 n : ZMod 2))

/-- Defining formula for `Theta`. -/
theorem Theta_def (n : ℕ) :
    Theta n = ((gamma n : ZMod 2), (alpha3 n : ZMod 2), (alpha5 n : ZMod 2)) := by
  rfl

/-- First component $\Theta_1(n) = \gamma(n) \bmod 2$. -/
def Theta1 (n : ℕ) : ZMod 2 :=
  (gamma n : ZMod 2)

/-- Defining formula for `Theta1`. -/
theorem Theta1_def (n : ℕ) : Theta1 n = (gamma n : ZMod 2) := by
  rfl

/-- Second component $\Theta_2(n) = \alpha_3(n) \bmod 2$. -/
def Theta2 (n : ℕ) : ZMod 2 :=
  (alpha3 n : ZMod 2)

/-- Defining formula for `Theta2`. -/
theorem Theta2_def (n : ℕ) : Theta2 n = (alpha3 n : ZMod 2) := by
  rfl

/-- Third component $\Theta_3(n) = \alpha_5(n) \bmod 2$. -/
def Theta3 (n : ℕ) : ZMod 2 :=
  (alpha5 n : ZMod 2)

/-- Defining formula for `Theta3`. -/
theorem Theta3_def (n : ℕ) : Theta3 n = (alpha5 n : ZMod 2) := by
  rfl

/-- Decomposition of `Theta n` into its three components. -/
theorem Theta_eq_prod (n : ℕ) : Theta n = (Theta1 n, Theta2 n, Theta3 n) := by
  rfl

/-- `Theta 0 = (0, 0, 0)`. -/
@[simp, grind =]
theorem Theta_zero : Theta 0 = (0, 0, 0) := by
  simp [Theta_def]

/-- `Theta1 0 = 0`. -/
@[simp, grind =]
theorem Theta1_zero : Theta1 0 = 0 := by
  simp [Theta1_def]

/-- `Theta2 0 = 0`. -/
@[simp, grind =]
theorem Theta2_zero : Theta2 0 = 0 := by
  simp [Theta2_def]

/-- `Theta3 0 = 0`. -/
@[simp, grind =]
theorem Theta3_zero : Theta3 0 = 0 := by
  simp [Theta3_def]

/-- The fiber $\bar{S}_{(x,y,z)} = \{n \in \mathbb{N} \mid \Theta(n) = (x, y, z)\}$. -/
def sbarTriple (t : ZMod 2 × ZMod 2 × ZMod 2) : Set ℕ :=
  {n | Theta n = t}

/-- Membership characterization for `sbarTriple`. -/
@[simp, grind =]
theorem mem_sbarTriple_iff {t : ZMod 2 × ZMod 2 × ZMod 2} {n : ℕ} :
    n ∈ sbarTriple t ↔ Theta n = t := by
  rfl

/-- The counting function
$\bar{S}_{(x,y,z)}(n) = \#\{1 \le r \le n \mid \Theta(r) = (x, y, z)\}$. -/
def sbarTripleCount (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r ↦ Theta r = t)).card

/-- Defining formula for `sbarTripleCount`. -/
theorem sbarTripleCount_def (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) :
    sbarTripleCount t n = ((Finset.Icc 1 n).filter (fun r ↦ Theta r = t)).card := by
  rfl

/-- `sbarTripleCount t 0 = 0`. -/
@[simp, grind =]
theorem sbarTripleCount_zero (t : ZMod 2 × ZMod 2 × ZMod 2) : sbarTripleCount t 0 = 0 := by
  simp [sbarTripleCount_def]

/-- The interval counting function
$\bar{S}_{(x,y,z)}(m, n) = \#\{m < r \le n \mid \Theta(r) = (x, y, z)\}$. -/
def sbarTripleIntervalCount (t : ZMod 2 × ZMod 2 × ZMod 2) (m n : ℕ) : ℕ :=
  ((Finset.Ioc m n).filter (fun r ↦ Theta r = t)).card

/-- Defining formula for `sbarTripleIntervalCount`. -/
theorem sbarTripleIntervalCount_def (t : ZMod 2 × ZMod 2 × ZMod 2) (m n : ℕ) :
    sbarTripleIntervalCount t m n = ((Finset.Ioc m n).filter (fun r ↦ Theta r = t)).card := by
  rfl

/-- On `(0, n]`, `sbarTripleIntervalCount t 0 n` coincides with `sbarTripleCount t n`. -/
@[simp, grind =]
theorem sbarTripleIntervalCount_zero (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) :
    sbarTripleIntervalCount t 0 n = sbarTripleCount t n := by
  rw [sbarTripleIntervalCount_def, sbarTripleCount_def, finset_Ioc_zero_eq_Icc_one]

/-- Additivity of `sbarTripleIntervalCount` across consecutive intervals. -/
theorem sbarTripleIntervalCount_add_sbarTripleIntervalCount (t : ZMod 2 × ZMod 2 × ZMod 2)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sbarTripleIntervalCount t a b + sbarTripleIntervalCount t b c =
      sbarTripleIntervalCount t a c := by
  rw [sbarTripleIntervalCount_def, sbarTripleIntervalCount_def, sbarTripleIntervalCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc hab hbc]
  · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

/-- For $m \le n$, $\bar{S}_{(x,y,z)}(m, n) = \bar{S}_{(x,y,z)}(n) - \bar{S}_{(x,y,z)}(m)$. -/
theorem sbarTripleIntervalCount_eq_sub (t : ZMod 2 × ZMod 2 × ZMod 2) {m n : ℕ} (hmn : m ≤ n) :
    sbarTripleIntervalCount t m n = sbarTripleCount t n - sbarTripleCount t m := by
  have h := sbarTripleIntervalCount_add_sbarTripleIntervalCount t (Nat.zero_le m) hmn
  rw [sbarTripleIntervalCount_zero, sbarTripleIntervalCount_zero] at h
  omega

end ParityTriple

/-! ### Gaps and runs in subsets of $\mathbb{N}$ -/

section GapsAndRuns

/-- A positive integer $g$ is a gap length in a set $A \subseteq \mathbb{N}$ if there exist
consecutive elements $x, x + g \in A$ with no element of $A$ strictly between them. -/
def IsGap (A : Set ℕ) (g : ℕ) : Prop :=
  0 < g ∧ ∃ x : ℕ, x ∈ A ∧ x + g ∈ A ∧ ∀ j : ℕ, 0 < j → j < g → x + j ∉ A

/-- Unfolding characterization of `IsGap`. -/
@[simp, grind =]
theorem isGap_iff {A : Set ℕ} {g : ℕ} :
    IsGap A g ↔ 0 < g ∧ ∃ x : ℕ, x ∈ A ∧ x + g ∈ A ∧ ∀ j : ℕ, 0 < j → j < g → x + j ∉ A := by
  rfl

/-- A positive integer $r$ is a maximal run length in a set $A \subseteq \mathbb{N}$ if there
exists $x \in \mathbb{N}$ such that $x, x + 1, \dots, x + r - 1 \in A$, $x + r \notin A$, and
(when $x \ge 1$) $x - 1 \notin A$. -/
def IsRun (A : Set ℕ) (r : ℕ) : Prop :=
  0 < r ∧ ∃ x : ℕ,
    (∀ j : ℕ, j < r → x + j ∈ A) ∧ x + r ∉ A ∧ (0 < x → x - 1 ∉ A)

/-- Unfolding characterization of `IsRun`. -/
@[simp, grind =]
theorem isRun_iff {A : Set ℕ} {r : ℕ} :
    IsRun A r ↔ 0 < r ∧ ∃ x : ℕ,
      (∀ j : ℕ, j < r → x + j ∈ A) ∧ x + r ∉ A ∧ (0 < x → x - 1 ∉ A) := by
  rfl

/-- A run of length $r$ in $\bar{S}$ corresponds bijectively to a gap of length $r + 1$ in $S$. -/
theorem isRun_sbar_iff_isGap_s {r : ℕ} (hr : 0 < r) :
    IsRun SBar r ↔ IsGap S (r + 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, x, hrun, hafter, hbefore⟩
    have hx0 : 0 < x := by
      rcases eq_or_ne x 0 with rfl | hx
      · exact False.elim (zero_notMem_SBar (hrun 0 hr))
      · omega
    refine ⟨by omega, x - 1, ?_, ?_, ?_⟩
    · have h1 := hbefore hx0
      simpa [mem_SBar_iff_not_mem_S] using h1
    · have h2 : x - 1 + (r + 1) = x + r := by omega
      rw [h2]
      simpa [mem_SBar_iff_not_mem_S] using hafter
    · intro j hj0 hjr hmem
      have h3 : x - 1 + j = x + (j - 1) := by omega
      rw [h3] at hmem
      exact hrun (j - 1) (by omega) hmem
  · rintro ⟨_, y, hy0, hyr, hmid⟩
    refine ⟨hr, y + 1, ?_, ?_, ?_⟩
    · intro j hj hmem
      have h1 := hmid (j + 1) (by omega) (by omega)
      have h2 : y + (j + 1) = y + 1 + j := by omega
      rw [h2] at h1
      exact h1 hmem
    · have h3 : y + 1 + r = y + (r + 1) := by omega
      rw [h3]
      simpa [mem_SBar_iff_not_mem_S] using hyr
    · intro _
      simpa [mem_SBar_iff_not_mem_S] using hy0

/-- A run of length $r$ starting at a positive integer in $S$ corresponds to a gap of length
$r + 1$ in $\bar{S}$. -/
theorem isGap_sbar_succ_iff_exists_pos_run_s {r : ℕ} (hr : 0 < r) :
    IsGap SBar (r + 1) ↔
      ∃ x : ℕ, 0 < x ∧ (∀ j : ℕ, j < r → x + j ∈ S) ∧ x + r ∉ S ∧ x - 1 ∉ S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, y, hy0, hyr, hmid⟩
    refine ⟨y + 1, by omega, ?_, ?_, ?_⟩
    · intro j hj
      have h1 := hmid (j + 1) (by omega) (by omega)
      have h2 : y + (j + 1) = y + 1 + j := by omega
      rw [h2] at h1
      simpa [mem_SBar_iff_not_mem_S] using h1
    · have h3 : y + 1 + r = y + (r + 1) := by omega
      rw [h3]
      exact hyr
    · simpa using hy0
  · rintro ⟨x, hx0, hrun, hafter, hbefore⟩
    refine ⟨by omega, x - 1, hbefore, ?_, ?_⟩
    · have h1 : x - 1 + (r + 1) = x + r := by omega
      rw [h1]
      exact hafter
    · intro j hj0 hjr
      have h2 : x - 1 + j = x + (j - 1) := by omega
      rw [h2]
      simpa [mem_SBar_iff_not_mem_S] using hrun (j - 1) (by omega)

end GapsAndRuns

end Papers.arxiv_2203_16469
