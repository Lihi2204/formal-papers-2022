module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.MonomerDimer

/-!
# Colored Monomer-Dimer Tilings of a Honeycomb Strip and Combinatorial Identities

Formalization of Sections 3 and 4 of Došlić and Podrug (`arXiv:2203.11761v1`), enumerating
monomer-dimer tilings of the honeycomb strip $H_n$ when monomers carry $a$ colors and dimers carry
$b$ colors ($h_n^{a,b}$, `coloredMDTilingCount a b n`), establishing its four-term recurrence,
bivariate polynomial expansion in $c_{n,k}$, and combinatorial identities generalizing Dresden and
Ziqian's tetranacci identities.

## Main declarations

- `coloredMDTilingCount`, `coloredMDTilingCountInt`, `coloredMDTilingCount_eq_card_coloredTilings`,
  `coloredMDTilingCount_eq_sum_mdTilings`: colored monomer-dimer tiling count $h_n^{a,b}$, its
  integer-indexed extension, bijection with colored tilings, and expansion over uncolored tilings.
- `coloredMDTilingCount_zero`, `coloredMDTilingCount_one`, `coloredMDTilingCount_two`,
  `coloredMDTilingCount_three`, `coloredMDTilingCount_four`, `coloredMDTilingCount_five`,
  `coloredMDTilingCount_six`: initial values and Table 3 evaluations for $0 \le n \le 6$.
- `coloredMDTilingCount_add_four`, `coloredMDTilingCount_recurrence`: Theorem 3 four-term
  recurrence
  $h_n^{a,b} = a h_{n-1}^{a,b} + b h_{n-2}^{a,b} + a b h_{n-3}^{a,b} + b^2 h_{n-4}^{a,b}$.
- `coloredMDTilingCount_eq_sum_mdTilingCount`, `coloredMDTilingCount_eq_sum_choose`: Theorem 4
  polynomial and double binomial sum formulas for $h_n^{a,b}$.
- `coloredMDTilingCount_one_one`, `coloredMDTilingCount_one_one_eq_tetranacci`: specialization
  $h_n^{1,1} = h_n = Q_{n+3}$.
- `coloredMDTilingCount_add`, `tetranacci_add_add_three`: Theorem 5 convolution identity for
  $h_{m+n}^{a,b}$ and its tetranacci specialization $Q_{m+n+3}$.
- `coloredMDTilingCount_sub_pow`, `coloredMDTilingCount_sub_pow_of_three_le`,
  `tetranacci_add_three_sub_one`: Theorem 6 identity for $h_n^{a,b} - a^n$ counting tilings with at
  least one dimer, together with its $a = b = 1$ tetranacci corollary.
- `coloredMDTilingCount_two_mul_sub_pow_mul_fib`, `coloredMDTilingCount_two_mul_sub_one`,
  `coloredMDTilingCount_two_mul_sub_one_eq_sum_int`,
  `not_coloredMDTilingCount_two_mul_sub_one_eq_paper_sum`: Theorem 7 identities counting tilings of
  even and odd strips with at least one monomer, and refutation of the unshifted sum in Eq. (4.4).

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1:
- Section 3, lines 748–765 & Table 3 (`\label{First values h_{a,b,n}}`, lines 948–962):
  `coloredMDTilingCount`, `coloredMDTilingCountInt`, `coloredMDTilingCount_eq_card_coloredTilings`,
  `coloredMDTilingCount_eq_sum_mdTilings`, and `coloredMDTilingCount_zero` through
  `coloredMDTilingCount_six`.
- Section 3, Theorem 3 (lines 838–946): `coloredMDTilingCount_add_four`,
  `coloredMDTilingCount_recurrence`.
- Section 3, Theorem 4 (lines 967–985): `coloredMDTilingCount_eq_sum_mdTilingCount`,
  `coloredMDTilingCount_eq_sum_choose`.
- Section 4, lines 991–992: `coloredMDTilingCount_one_one`,
  `coloredMDTilingCount_one_one_eq_tetranacci`.
- Section 4, Theorem 5 (lines 994–1153): `coloredMDTilingCount_add`, `tetranacci_add_add_three`.
- Section 4, Theorem 6 (lines 1157–1191): `coloredMDTilingCount_sub_pow`,
  `coloredMDTilingCount_sub_pow_of_three_le`, `tetranacci_add_three_sub_one`.
- Section 4, Theorem 7 (lines 1196–1291): `coloredMDTilingCount_two_mul_sub_pow_mul_fib`,
  `coloredMDTilingCount_two_mul_sub_one`, `coloredMDTilingCount_two_mul_sub_one_eq_sum_int`,
  `not_coloredMDTilingCount_two_mul_sub_one_eq_paper_sum`.

## Formalization Notes

- In Section 4, Theorem 7, Eq. (4.4) (line 1200 of `arXiv:2203.11761v1`), the second identity is
  printed as $h_{2n-1}^{a,b} = a \sum_{k=0}^{n} b^k h_{n-2k-1}^{a,b} F_{k+2}$ with subscript
  $n - 2k - 1$ instead of $2n - 2k - 2$. At $a = b = 1$ and $n = 2$, the left-hand side is
  $h_3^{1,1} = 4$ while the printed sum evaluates to $1$ (or $6$ under truncated subtraction).
  Replacing $n - 2k - 1$ by $2n - 2k - 2$ (summing over $0 \le k \le n - 1$, or over
  $0 \le k \le n$ with $h_{-2}^{a,b} = 0$) matches the proof on lines 1286–1289. Recorded by
  `not_coloredMDTilingCount_two_mul_sub_one_eq_paper_sum`, `coloredMDTilingCount_two_mul_sub_one`,
  and `coloredMDTilingCount_two_mul_sub_one_eq_sum_int`.
-/

public section

namespace Papers.arxiv_2203_11761

open Finset

/-! ### 1. Colored Monomer-Dimer Tilings and Initial Values -/

/-- The number $h_n^{a,b}$ of colored monomer-dimer tilings of the honeycomb strip $H_n$ when
monomers can be colored in `a` colors and dimers in `b` colors. -/
def coloredMDTilingCount (a b n : ℕ) : ℕ :=
  ∑ T ∈ mdTilings n, a ^ monomerCount T * b ^ dimerCount T

/-- Definitional unfolding of `coloredMDTilingCount`. -/
theorem coloredMDTilingCount_def (a b n : ℕ) :
    coloredMDTilingCount a b n = ∑ T ∈ mdTilings n, a ^ monomerCount T * b ^ dimerCount T := by
  rfl

/-- Expansion of $h_n^{a,b}$ as a sum over all uncolored monomer-dimer tilings of $H_n$. -/
theorem coloredMDTilingCount_eq_sum_mdTilings (a b n : ℕ) :
    coloredMDTilingCount a b n = ∑ T ∈ mdTilings n, a ^ monomerCount T * b ^ dimerCount T := by
  rfl

/-- Decidable-if `Fintype` helper for dependent tile colorings. -/
local instance instFintypeIte.{u} {p : Prop} [Decidable p] {α β : Type u} [Fintype α] [Fintype β] :
    Fintype (if p then α else β) := by
  split_ifs <;> infer_instance

/-- `coloredMDTilingCount a b n` equals the cardinality of the dependent type of colored
monomer-dimer tilings of $H_n$, assigning `Fin a` to monomers and `Fin b` to dimers. -/
theorem coloredMDTilingCount_eq_card_coloredTilings (a b n : ℕ) :
    coloredMDTilingCount a b n =
      Fintype.card
        ((T : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) ×
          ((I : T.1.parts) → if #I.1 = 1 then Fin a else Fin b)) := by
  rw [coloredMDTilingCount_def, Fintype.card_sigma, mdTilings_def,
    Finset.sum_subtype (Finset.univ.filter IsMDTiling)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun T ↦ a ^ monomerCount T * b ^ dimerCount T)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Fintype.card_pi,
    Finset.prod_coe_sort T.1.parts (fun I ↦ Fintype.card (if #I = 1 then Fin a else Fin b))]
  have hterm : ∀ I ∈ T.1.parts,
      Fintype.card (if #I = 1 then Fin a else Fin b) = if #I = 1 then a else b := by
    intro I _
    split_ifs <;> simp
  rw [Finset.prod_congr rfl hterm]
  have hsplit : T.1.parts =
      (T.1.parts.filter fun I ↦ #I = 1) ∪ (T.1.parts.filter fun I ↦ #I = 2) := by
    ext I
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hI ↦ (isMDTiling_iff.mp T.2 I hI).card_eq_one_or_two.imp
        (fun h ↦ ⟨hI, h⟩) (fun h ↦ ⟨hI, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (T.1.parts.filter fun I ↦ #I = 1) (T.1.parts.filter fun I ↦ #I = 2) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hp1 : (∏ I ∈ T.1.parts.filter fun I ↦ #I = 1, if #I = 1 then a else b) =
      a ^ monomerCount T.1 := by
    have hc : ∀ I ∈ T.1.parts.filter fun I ↦ #I = 1, (if #I = 1 then a else b) = a := by
      intro I hI
      simp [(Finset.mem_filter.mp hI).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, monomerCount_def]
  have hp2 : (∏ I ∈ T.1.parts.filter fun I ↦ #I = 2, if #I = 1 then a else b) =
      b ^ dimerCount T.1 := by
    have hc : ∀ I ∈ T.1.parts.filter fun I ↦ #I = 2, (if #I = 1 then a else b) = b := by
      intro I hI
      have h2 := (Finset.mem_filter.mp hI).2
      simp [show #I ≠ 1 by omega]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, dimerCount_def]
  rw [hp1, hp2]

/-- Integer-indexed extension of `coloredMDTilingCount`: equals `coloredMDTilingCount a b n.toNat`
when `0 ≤ n`, and `0` when `n < 0`. -/
def coloredMDTilingCountInt (a b : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then coloredMDTilingCount a b n.toNat else 0

/-- Definitional unfolding of `coloredMDTilingCountInt`. -/
theorem coloredMDTilingCountInt_def (a b : ℕ) (n : ℤ) :
    coloredMDTilingCountInt a b n = if 0 ≤ n then coloredMDTilingCount a b n.toNat else 0 := by
  rfl

@[simp, grind =]
theorem coloredMDTilingCountInt_ofNat (a b n : ℕ) :
    coloredMDTilingCountInt a b n = coloredMDTilingCount a b n := by
  simp [coloredMDTilingCountInt]

/-- `coloredMDTilingCountInt a b n` vanishes whenever `n < 0`. -/
theorem coloredMDTilingCountInt_of_neg (a b : ℕ) {n : ℤ} (hn : n < 0) :
    coloredMDTilingCountInt a b n = 0 := by
  simp [coloredMDTilingCountInt, not_le.mpr hn]

/-! ### 2. Theorem 4: Polynomial and Double Binomial Sum Expansions -/

/-- **Theorem 4 (polynomial expansion)**:
$h_n^{a,b} = \sum_{k=0}^{\lfloor n/2 \rfloor} c_{n,k} a^{n-2k} b^k$. -/
theorem coloredMDTilingCount_eq_sum_mdTilingCount (a b n : ℕ) :
    coloredMDTilingCount a b n =
      ∑ k ∈ Finset.range (n / 2 + 1), mdTilingCount n k * a ^ (n - 2 * k) * b ^ k := by
  rw [coloredMDTilingCount_def]
  have hmaps : ∀ T ∈ mdTilings n, dimerCount T ∈ Finset.range (n / 2 + 1) := fun T hT ↦ by
    have := monomerCount_add_two_mul_dimerCount (mem_mdTilings_iff.mp hT)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ T ∈ (mdTilings n).filter (fun T ↦ dimerCount T = k),
      a ^ monomerCount T * b ^ dimerCount T =
      ∑ _ ∈ (mdTilings n).filter (fun T ↦ dimerCount T = k), a ^ (n - 2 * k) * b ^ k := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rcases Finset.mem_filter.mp hT with ⟨hTm, hdk⟩
    have hm := monomerCount_add_two_mul_dimerCount (mem_mdTilings_iff.mp hTm)
    rw [hdk, show monomerCount T = n - 2 * k by omega]
  rw [hcongr, Finset.sum_const, smul_eq_mul, ← mdTilingsWithDimers_def, ← mdTilingCount_def,
    mul_assoc]

/-- **Theorem 4 (double binomial sum)**:
$h_n^{a,b} = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{m=0}^{k}
\binom{n-k-m}{m}\binom{n-k-m}{k-m} a^{n-2k} b^k$. -/
theorem coloredMDTilingCount_eq_sum_choose (a b n : ℕ) :
    coloredMDTilingCount a b n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ∑ m ∈ Finset.range (k + 1),
          (n - k - m).choose m * (n - k - m).choose (k - m) * a ^ (n - 2 * k) * b ^ k := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mdTilingCount_eq_sum_choose_sub, Finset.sum_mul, Finset.sum_mul]

/-! ### 3. Initial Values and Table 3 -/

/-- Initial value $h_0^{a,b} = 1$. -/
@[simp]
theorem coloredMDTilingCount_zero (a b : ℕ) : coloredMDTilingCount a b 0 = 1 := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp

/-- Initial value $h_1^{a,b} = a$. -/
theorem coloredMDTilingCount_one (a b : ℕ) : coloredMDTilingCount a b 1 = a := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp

/-- Initial value $h_2^{a,b} = a^2 + b$. -/
theorem coloredMDTilingCount_two (a b : ℕ) : coloredMDTilingCount a b 2 = a ^ 2 + b := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp [Finset.sum_range_succ, mdTilingCount_two_one]

/-- Initial value $h_3^{a,b} = a^3 + 3ab$. -/
theorem coloredMDTilingCount_three (a b : ℕ) : coloredMDTilingCount a b 3 = a ^ 3 + 3 * a * b := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp [Finset.sum_range_succ, mdTilingCount_three_one]

/-- Table 3 entry $h_4^{a,b} = a^4 + 5a^2b + 2b^2$. -/
theorem coloredMDTilingCount_four (a b : ℕ) :
    coloredMDTilingCount a b 4 = a ^ 4 + 5 * a ^ 2 * b + 2 * b ^ 2 := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp [Finset.sum_range_succ, mdTilingCount_four_one, mdTilingCount_four_two]

/-- Table 3 entry $h_5^{a,b} = a^5 + 7a^3b + 7ab^2$. -/
theorem coloredMDTilingCount_five (a b : ℕ) :
    coloredMDTilingCount a b 5 = a ^ 5 + 7 * a ^ 3 * b + 7 * a * b ^ 2 := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp [Finset.sum_range_succ, mdTilingCount_five_one, mdTilingCount_five_two]

/-- Table 3 entry $h_6^{a,b} = a^6 + 9a^4b + 16a^2b^2 + 3b^3$. -/
theorem coloredMDTilingCount_six (a b : ℕ) :
    coloredMDTilingCount a b 6 = a ^ 6 + 9 * a ^ 4 * b + 16 * a ^ 2 * b ^ 2 + 3 * b ^ 3 := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  simp [Finset.sum_range_succ, mdTilingCount_six_one, mdTilingCount_six_two,
    mdTilingCount_six_three]

/-! ### 4. Theorem 3: Four-Term Recurrence and $a = b = 1$ Specialization -/

private lemma sum_mdTilingCount_mul_pow_eq (a b n M : ℕ) (hM : n / 2 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), mdTilingCount n k * a ^ (n - 2 * k) * b ^ k =
      coloredMDTilingCount a b n := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [mdTilingCount_eq_zero_of_div_lt (by omega), zero_mul, zero_mul]

/-- **Theorem 3 (shifted form)**: four-term linear recurrence for $h_n^{a,b}$:
$h_{n+4}^{a,b} = a h_{n+3}^{a,b} + b h_{n+2}^{a,b} + a b h_{n+1}^{a,b} + b^2 h_n^{a,b}$. -/
theorem coloredMDTilingCount_add_four (a b n : ℕ) :
    coloredMDTilingCount a b (n + 4) =
      a * coloredMDTilingCount a b (n + 3) +
        b * coloredMDTilingCount a b (n + 2) +
        a * b * coloredMDTilingCount a b (n + 1) +
        b ^ 2 * coloredMDTilingCount a b n := by
  let M := n + 2
  rw [← sum_mdTilingCount_mul_pow_eq a b (n + 4) (M + 2) (by omega),
    ← sum_mdTilingCount_mul_pow_eq a b (n + 3) (M + 2) (by omega),
    ← sum_mdTilingCount_mul_pow_eq a b (n + 2) (M + 1) (by omega),
    ← sum_mdTilingCount_mul_pow_eq a b (n + 1) (M + 1) (by omega),
    ← sum_mdTilingCount_mul_pow_eq a b n M (by omega)]
  have hstep : ∀ k : ℕ,
      mdTilingCount (n + 4) k * a ^ (n + 4 - 2 * k) * b ^ k =
        mdTilingCount (n + 3) k * a ^ (n + 4 - 2 * k) * b ^ k +
          mdTilingCountInt ((n + 2 : ℕ) : ℤ) ((k : ℤ) - 1) * a ^ (n + 4 - 2 * k) * b ^ k +
          mdTilingCountInt ((n + 1 : ℕ) : ℤ) ((k : ℤ) - 1) * a ^ (n + 4 - 2 * k) * b ^ k +
          mdTilingCountInt (n : ℤ) ((k : ℤ) - 2) * a ^ (n + 4 - 2 * k) * b ^ k := by
    intro k
    have hr := mdTilingCountInt_recurrence (n := ((n + 4 : ℕ) : ℤ)) (by omega) k
    have h1 : ((n + 4 : ℕ) : ℤ) - 1 = ((n + 3 : ℕ) : ℤ) := by omega
    have h2 : ((n + 4 : ℕ) : ℤ) - 2 = ((n + 2 : ℕ) : ℤ) := by omega
    have h3 : ((n + 4 : ℕ) : ℤ) - 3 = ((n + 1 : ℕ) : ℤ) := by omega
    have h4 : ((n + 4 : ℕ) : ℤ) - 4 = (n : ℤ) := by omega
    rw [mdTilingCountInt_ofNat, h1, h2, h3, h4, mdTilingCountInt_ofNat] at hr
    rw [hr]
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  have hs1 : ∑ k ∈ Finset.range (M + 3),
      mdTilingCount (n + 3) k * a ^ (n + 4 - 2 * k) * b ^ k =
      a * ∑ k ∈ Finset.range (M + 3),
        mdTilingCount (n + 3) k * a ^ (n + 3 - 2 * k) * b ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 2 * k ≤ n + 3
    · rw [show n + 4 - 2 * k = (n + 3 - 2 * k) + 1 by omega, pow_succ']
      ring
    · rw [mdTilingCount_eq_zero_of_lt (by omega)]
      ring
  have hs2 : ∑ k ∈ Finset.range (M + 3),
      mdTilingCountInt ((n + 2 : ℕ) : ℤ) ((k : ℤ) - 1) * a ^ (n + 4 - 2 * k) * b ^ k =
      b * ∑ j ∈ Finset.range (M + 2),
        mdTilingCount (n + 2) j * a ^ (n + 2 - 2 * j) * b ^ j := by
    rw [Finset.sum_range_succ', mdTilingCountInt_of_neg_right _ (by omega), zero_mul, zero_mul,
      Nat.add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, mdTilingCountInt_ofNat,
      show n + 4 - 2 * (j + 1) = n + 2 - 2 * j by omega, pow_succ']
    ring
  have hs3 : ∑ k ∈ Finset.range (M + 3),
      mdTilingCountInt ((n + 1 : ℕ) : ℤ) ((k : ℤ) - 1) * a ^ (n + 4 - 2 * k) * b ^ k =
      a * b * ∑ j ∈ Finset.range (M + 2),
        mdTilingCount (n + 1) j * a ^ (n + 1 - 2 * j) * b ^ j := by
    rw [Finset.sum_range_succ', mdTilingCountInt_of_neg_right _ (by omega), zero_mul, zero_mul,
      Nat.add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, mdTilingCountInt_ofNat]
    by_cases hj : 2 * j ≤ n + 1
    · rw [show n + 4 - 2 * (j + 1) = (n + 1 - 2 * j) + 1 by omega, pow_succ', pow_succ']
      ring
    · rw [mdTilingCount_eq_zero_of_lt (by omega)]
      ring
  have hs4 : ∑ k ∈ Finset.range (M + 3),
      mdTilingCountInt (n : ℤ) ((k : ℤ) - 2) * a ^ (n + 4 - 2 * k) * b ^ k =
      b ^ 2 * ∑ j ∈ Finset.range (M + 1),
        mdTilingCount n j * a ^ (n - 2 * j) * b ^ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      mdTilingCountInt_of_neg_right _ (by omega),
      mdTilingCountInt_of_neg_right _ (by omega),
      zero_mul, zero_mul, zero_mul, zero_mul, Nat.add_zero, Nat.add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j + 1 + 1 : ℕ) : ℤ) - 2 = (j : ℤ) by omega, mdTilingCountInt_ofNat,
      show n + 4 - 2 * (j + 1 + 1) = n - 2 * j by omega,
      show j + 1 + 1 = j + 2 by omega, pow_add]
    ring
  rw [hs1, hs2, hs3, hs4]

/-- **Theorem 3 (subtraction form for `4 ≤ n`)**:
$h_n^{a,b} = a h_{n-1}^{a,b} + b h_{n-2}^{a,b} + a b h_{n-3}^{a,b} + b^2 h_{n-4}^{a,b}$. -/
theorem coloredMDTilingCount_recurrence (a b : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    coloredMDTilingCount a b n =
      a * coloredMDTilingCount a b (n - 1) +
        b * coloredMDTilingCount a b (n - 2) +
        a * b * coloredMDTilingCount a b (n - 3) +
        b ^ 2 * coloredMDTilingCount a b (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simpa using coloredMDTilingCount_add_four a b m

/-- Setting $a = b = 1$ recovers the uncolored monomer-dimer tiling count $h_n^{1,1} = h_n$. -/
@[simp]
theorem coloredMDTilingCount_one_one (n : ℕ) :
    coloredMDTilingCount 1 1 n = totalMDTilingCount n := by
  simp [coloredMDTilingCount_eq_sum_mdTilingCount, sum_mdTilingCount_eq_total]

/-- Setting $a = b = 1$ yields the shifted tetranacci numbers $h_n^{1,1} = Q_{n+3}$. -/
theorem coloredMDTilingCount_one_one_eq_tetranacci (n : ℕ) :
    coloredMDTilingCount 1 1 n = tetranacci (n + 3) :=
  (coloredMDTilingCount_one_one n).trans (totalMDTilingCount_eq_tetranacci n)

/-! ### 5. Theorem 5: Convolution Identity for $h_{m+n}^{a,b}$ -/

private lemma coloredMDTilingCountInt_recurrence_of_one_le (a b : ℕ) {z : ℤ} (hz : 1 ≤ z) :
    coloredMDTilingCountInt a b z =
      a * coloredMDTilingCountInt a b (z - 1) +
        b * coloredMDTilingCountInt a b (z - 2) +
        a * b * coloredMDTilingCountInt a b (z - 3) +
        b ^ 2 * coloredMDTilingCountInt a b (z - 4) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
  rw [coloredMDTilingCountInt_ofNat]
  match n with
  | 0 => omega
  | 1 =>
    rw [coloredMDTilingCount_one,
      show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 2 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 3 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 4 < 0 by omega)]
    ring
  | 2 =>
    rw [coloredMDTilingCount_two,
      show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by omega,
      show ((2 : ℕ) : ℤ) - 2 = (0 : ℕ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat,
      coloredMDTilingCount_one, coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((2 : ℕ) : ℤ) - 3 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((2 : ℕ) : ℤ) - 4 < 0 by omega)]
    ring
  | 3 =>
    rw [coloredMDTilingCount_three,
      show ((3 : ℕ) : ℤ) - 1 = (2 : ℕ) by omega,
      show ((3 : ℕ) : ℤ) - 2 = (1 : ℕ) by omega,
      show ((3 : ℕ) : ℤ) - 3 = (0 : ℕ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat,
      coloredMDTilingCount_two, coloredMDTilingCount_one, coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((3 : ℕ) : ℤ) - 4 < 0 by omega)]
    ring
  | m + 4 =>
    rw [coloredMDTilingCount_add_four,
      show ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) by omega,
      show ((m + 4 : ℕ) : ℤ) - 2 = ((m + 2 : ℕ) : ℤ) by omega,
      show ((m + 4 : ℕ) : ℤ) - 3 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 4 : ℕ) : ℤ) - 4 = (m : ℤ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat]

private def addConvRhs (a b : ℕ) (m : ℕ) (n : ℕ) : ℕ :=
  coloredMDTilingCountInt a b m * coloredMDTilingCountInt a b n +
    coloredMDTilingCountInt a b ((m : ℤ) - 1) *
      (b * coloredMDTilingCountInt a b ((n : ℤ) - 1) +
        a * b * coloredMDTilingCountInt a b ((n : ℤ) - 2) +
        b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 3)) +
    coloredMDTilingCountInt a b ((m : ℤ) - 2) *
      (a * b * coloredMDTilingCountInt a b ((n : ℤ) - 1) +
        b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 2)) +
    b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 1) *
      coloredMDTilingCountInt a b ((m : ℤ) - 3)

private lemma addConvRhs_add_four (a b m n : ℕ) :
    addConvRhs a b (m + 4) n =
      a * addConvRhs a b (m + 3) n +
        b * addConvRhs a b (m + 2) n +
        a * b * addConvRhs a b (m + 1) n +
        b ^ 2 * addConvRhs a b m n := by
  have h0 := coloredMDTilingCountInt_recurrence_of_one_le a b (z := (m + 4 : ℕ)) (by omega)
  have h1 := coloredMDTilingCountInt_recurrence_of_one_le a b
    (z := ((m + 4 : ℕ) : ℤ) - 1) (by omega)
  have h2 := coloredMDTilingCountInt_recurrence_of_one_le a b
    (z := ((m + 4 : ℕ) : ℤ) - 2) (by omega)
  have h3 := coloredMDTilingCountInt_recurrence_of_one_le a b
    (z := ((m + 4 : ℕ) : ℤ) - 3) (by omega)
  conv_lhs =>
    unfold addConvRhs
    rw [h3, h2, h1, h0]
  conv_rhs =>
    unfold addConvRhs
  simp only [show ((m + 4 : ℕ) : ℤ) - 1 = (m : ℤ) + 3 by omega,
    show ((m + 4 : ℕ) : ℤ) - 2 = (m : ℤ) + 2 by omega,
    show ((m + 4 : ℕ) : ℤ) - 3 = (m : ℤ) + 1 by omega,
    show ((m + 4 : ℕ) : ℤ) - 4 = (m : ℤ) by omega,
    show ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 3 by omega,
    show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
    show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
    show (m : ℤ) + 3 - 1 = (m : ℤ) + 2 by omega,
    show (m : ℤ) + 3 - 2 = (m : ℤ) + 1 by omega,
    show (m : ℤ) + 3 - 3 = (m : ℤ) by omega,
    show (m : ℤ) + 3 - 4 = (m : ℤ) - 1 by omega,
    show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by omega,
    show (m : ℤ) + 2 - 2 = (m : ℤ) by omega,
    show (m : ℤ) + 2 - 3 = (m : ℤ) - 1 by omega,
    show (m : ℤ) + 2 - 4 = (m : ℤ) - 2 by omega,
    show (m : ℤ) + 1 - 1 = (m : ℤ) by omega,
    show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by omega,
    show (m : ℤ) + 1 - 3 = (m : ℤ) - 2 by omega,
    show (m : ℤ) + 1 - 4 = (m : ℤ) - 3 by omega]
  ring

/-- **Theorem 5**: breakability-point decomposition identity for $h_{m+n}^{a,b}$, valid for all
`m n : ℕ`:
$h_{m+n}^{a,b} = h_m^{a,b} h_n^{a,b} +
h_{m-1}^{a,b}(b h_{n-1}^{a,b} + a b h_{n-2}^{a,b} + b^2 h_{n-3}^{a,b}) +
h_{m-2}^{a,b}(a b h_{n-1}^{a,b} + b^2 h_{n-2}^{a,b}) +
b^2 h_{n-1}^{a,b} h_{m-3}^{a,b}$. -/
theorem coloredMDTilingCount_add (a b m n : ℕ) :
    coloredMDTilingCount a b (m + n) =
      coloredMDTilingCount a b m * coloredMDTilingCount a b n +
        coloredMDTilingCountInt a b ((m : ℤ) - 1) *
          (b * coloredMDTilingCountInt a b ((n : ℤ) - 1) +
            a * b * coloredMDTilingCountInt a b ((n : ℤ) - 2) +
            b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 3)) +
        coloredMDTilingCountInt a b ((m : ℤ) - 2) *
          (a * b * coloredMDTilingCountInt a b ((n : ℤ) - 1) +
            b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 2)) +
        b ^ 2 * coloredMDTilingCountInt a b ((n : ℤ) - 1) *
          coloredMDTilingCountInt a b ((m : ℤ) - 3) := by
  change coloredMDTilingCount a b (m + n) = addConvRhs a b m n
  have h1 : ∀ k : ℕ, coloredMDTilingCount a b (1 + k) = addConvRhs a b 1 k := by
    intro k
    have hr := coloredMDTilingCountInt_recurrence_of_one_le a b (z := (k + 1 : ℕ)) (by omega)
    rw [coloredMDTilingCountInt_ofNat, show k + 1 = 1 + k by omega] at hr
    rw [show ((1 + k : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      show ((1 + k : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega,
      show ((1 + k : ℕ) : ℤ) - 3 = (k : ℤ) - 2 by omega,
      show ((1 + k : ℕ) : ℤ) - 4 = (k : ℤ) - 3 by omega,
      coloredMDTilingCountInt_ofNat] at hr
    unfold addConvRhs
    simp only [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCount_one, coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 2 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 3 < 0 by omega)]
    rw [hr]
    ring
  have h2 : ∀ k : ℕ, coloredMDTilingCount a b (2 + k) = addConvRhs a b 2 k := by
    intro k
    have hr := coloredMDTilingCountInt_recurrence_of_one_le a b (z := (k + 2 : ℕ)) (by omega)
    rw [coloredMDTilingCountInt_ofNat, show k + 2 = 2 + k by omega] at hr
    have hk1 := h1 k
    unfold addConvRhs at hk1 ⊢
    simp only [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega,
      show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
      show ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCount_one, coloredMDTilingCount_two,
      coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 2 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 3 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((2 : ℕ) : ℤ) - 3 < 0 by omega)] at hk1 ⊢
    rw [show ((2 + k : ℕ) : ℤ) - 1 = ((1 + k : ℕ) : ℤ) by omega,
      show ((2 + k : ℕ) : ℤ) - 2 = (k : ℤ) by omega,
      show ((2 + k : ℕ) : ℤ) - 3 = (k : ℤ) - 1 by omega,
      show ((2 + k : ℕ) : ℤ) - 4 = (k : ℤ) - 2 by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat, hk1] at hr
    rw [hr]
    ring
  have h3 : ∀ k : ℕ, coloredMDTilingCount a b (3 + k) = addConvRhs a b 3 k := by
    intro k
    have hr := coloredMDTilingCountInt_recurrence_of_one_le a b (z := (k + 3 : ℕ)) (by omega)
    rw [coloredMDTilingCountInt_ofNat, show k + 3 = 3 + k by omega] at hr
    have hk1 := h1 k
    have hk2 := h2 k
    unfold addConvRhs at hk1 hk2 ⊢
    simp only [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega,
      show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
      show ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) by omega,
      show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) by omega,
      show ((3 : ℕ) : ℤ) - 2 = ((1 : ℕ) : ℤ) by omega,
      show ((3 : ℕ) : ℤ) - 3 = ((0 : ℕ) : ℤ) by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCount_one, coloredMDTilingCount_two,
      coloredMDTilingCount_three, coloredMDTilingCount_zero,
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 2 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 3 < 0 by omega),
      coloredMDTilingCountInt_of_neg a b (show ((2 : ℕ) : ℤ) - 3 < 0 by omega)] at hk1 hk2 ⊢
    rw [show ((3 + k : ℕ) : ℤ) - 1 = ((2 + k : ℕ) : ℤ) by omega,
      show ((3 + k : ℕ) : ℤ) - 2 = ((1 + k : ℕ) : ℤ) by omega,
      show ((3 + k : ℕ) : ℤ) - 3 = (k : ℤ) by omega,
      show ((3 + k : ℕ) : ℤ) - 4 = (k : ℤ) - 1 by omega,
      coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat,
      coloredMDTilingCountInt_ofNat, hk1, hk2] at hr
    rw [hr]
    ring
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      unfold addConvRhs
      rw [Nat.zero_add, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_zero, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCountInt_of_neg a b (show ((0 : ℕ) : ℤ) - 1 < 0 by omega),
        coloredMDTilingCountInt_of_neg a b (show ((0 : ℕ) : ℤ) - 2 < 0 by omega),
        coloredMDTilingCountInt_of_neg a b (show ((0 : ℕ) : ℤ) - 3 < 0 by omega)]
      ring
    | 1 => exact h1 n
    | 2 => exact h2 n
    | 3 => exact h3 n
    | r + 4 =>
      rw [show r + 4 + n = (r + n) + 4 by omega, coloredMDTilingCount_add_four, addConvRhs_add_four,
        show r + n + 3 = (r + 3) + n by omega, ih (r + 3) (by omega),
        show r + n + 2 = (r + 2) + n by omega, ih (r + 2) (by omega),
        show r + n + 1 = (r + 1) + n by omega, ih (r + 1) (by omega),
        ih r (by omega)]

private lemma coloredMDTilingCountInt_one_one_sub (k j : ℕ) (hj : j ≤ 3) :
    coloredMDTilingCountInt 1 1 ((k : ℤ) - j) = tetranacci (k + 3 - j) := by
  by_cases hjk : j ≤ k
  · rw [show (k : ℤ) - j = ((k - j : ℕ) : ℤ) by omega, coloredMDTilingCountInt_ofNat,
      coloredMDTilingCount_one_one_eq_tetranacci]
    congr 1
    omega
  · rw [coloredMDTilingCountInt_of_neg 1 1 (by omega)]
    rcases (by omega : k + 3 - j = 0 ∨ k + 3 - j = 1 ∨ k + 3 - j = 2) with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]

/-- Dresden-Ziqian tetranacci addition identity obtained by specializing Theorem 5 to
$a = b = 1$:
$Q_{m+n+3} = Q_{m+3} Q_{n+3} + Q_{m+2}(Q_{n+2} + Q_{n+1} + Q_n) +
Q_{m+1}(Q_{n+2} + Q_{n+1}) + Q_{n+2} Q_m$. -/
theorem tetranacci_add_add_three (m n : ℕ) :
    tetranacci (m + n + 3) =
      tetranacci (m + 3) * tetranacci (n + 3) +
        tetranacci (m + 2) * (tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n) +
        tetranacci (m + 1) * (tetranacci (n + 2) + tetranacci (n + 1)) +
        tetranacci (n + 2) * tetranacci m := by
  have h := coloredMDTilingCount_add 1 1 m n
  rw [coloredMDTilingCount_one_one_eq_tetranacci (m + n),
    coloredMDTilingCount_one_one_eq_tetranacci m,
    coloredMDTilingCount_one_one_eq_tetranacci n,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    coloredMDTilingCountInt_one_one_sub m 1 (by omega),
    coloredMDTilingCountInt_one_one_sub m 2 (by omega),
    coloredMDTilingCountInt_one_one_sub m 3 (by omega),
    coloredMDTilingCountInt_one_one_sub n 1 (by omega),
    coloredMDTilingCountInt_one_one_sub n 2 (by omega),
    coloredMDTilingCountInt_one_one_sub n 3 (by omega)] at h
  simpa using h

/-! ### 6. Theorem 6: Tilings Containing at Least One Dimer -/

private theorem pow_le_coloredMDTilingCount (a b n : ℕ) :
    a ^ n ≤ coloredMDTilingCount a b n := by
  rw [coloredMDTilingCount_eq_sum_mdTilingCount, Finset.sum_range_succ']
  simp

private def atLeastOneDimerRhs (a b n : ℕ) : ℕ :=
  b * coloredMDTilingCountInt a b ((n : ℤ) - 2) +
    2 * b * ∑ k ∈ Finset.Icc 3 n, a ^ (k - 2) * coloredMDTilingCount a b (n - k) +
    b ^ 2 * ∑ k ∈ Finset.Icc 3 n, a ^ (k - 3) * coloredMDTilingCountInt a b ((n : ℤ) - k - 1)

private lemma icc_three_add_four_eq (m : ℕ) :
    Finset.Icc 3 (m + 4) = insert 3 ((Finset.Icc 3 (m + 3)).image (· + 1)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  refine ⟨fun ⟨h3, h4⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le h3 with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
  · rcases h with rfl | ⟨a, ⟨ha3, ha4⟩, rfl⟩ <;> exact ⟨by omega, by omega⟩

private lemma atLeastOneDimerRhs_step (a b m : ℕ) :
    atLeastOneDimerRhs a b (m + 4) =
      a * atLeastOneDimerRhs a b (m + 3) +
        b * coloredMDTilingCount a b (m + 2) +
        a * b * coloredMDTilingCount a b (m + 1) +
        b ^ 2 * coloredMDTilingCount a b m := by
  unfold atLeastOneDimerRhs
  have hn4 : ((m + 4 : ℕ) : ℤ) - 2 = ((m + 2 : ℕ) : ℤ) := by omega
  have hn3 : ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hn4, hn3, coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat]
  have hs1 : ∑ k ∈ Finset.Icc 3 (m + 4),
      a ^ (k - 2) * coloredMDTilingCount a b (m + 4 - k) =
      a * coloredMDTilingCount a b (m + 1) +
        a * ∑ j ∈ Finset.Icc 3 (m + 3), a ^ (j - 2) * coloredMDTilingCount a b (m + 3 - j) := by
    rw [icc_three_add_four_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h), Finset.mul_sum]
    simp only [show 3 - 2 = 1 from rfl, pow_one, show m + 4 - 3 = m + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ', show m + 4 - (j + 1) = m + 3 - j by omega]
    ring
  have hs2 : ∑ k ∈ Finset.Icc 3 (m + 4),
      a ^ (k - 3) * coloredMDTilingCountInt a b (((m + 4 : ℕ) : ℤ) - k - 1) =
      coloredMDTilingCount a b m +
        a * ∑ j ∈ Finset.Icc 3 (m + 3),
          a ^ (j - 3) * coloredMDTilingCountInt a b (((m + 3 : ℕ) : ℤ) - j - 1) := by
    rw [icc_three_add_four_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul,
      show ((m + 4 : ℕ) : ℤ) - (3 : ℕ) - 1 = (m : ℤ) by omega, coloredMDTilingCountInt_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show j + 1 - 3 = (j - 3) + 1 by omega, pow_succ',
      show ((m + 4 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - 1 =
        ((m + 3 : ℕ) : ℤ) - (j : ℤ) - 1 by omega]
    ring
  rw [hs1, hs2]
  ring

/-- **Theorem 6**: enumeration of colored monomer-dimer tilings of $H_n$ (`1 ≤ n`) containing at
least one dimer:
$h_n^{a,b} - a^n = b h_{n-2}^{a,b} + 2b \sum_{k=3}^n a^{k-2} h_{n-k}^{a,b} +
b^2 \sum_{k=3}^n a^{k-3} h_{n-k-1}^{a,b}$. -/
theorem coloredMDTilingCount_sub_pow (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coloredMDTilingCount a b n - a ^ n =
      b * coloredMDTilingCountInt a b ((n : ℤ) - 2) +
        2 * b * ∑ k ∈ Finset.Icc 3 n, a ^ (k - 2) * coloredMDTilingCount a b (n - k) +
        b ^ 2 * ∑ k ∈ Finset.Icc 3 n,
          a ^ (k - 3) * coloredMDTilingCountInt a b ((n : ℤ) - k - 1) := by
  change coloredMDTilingCount a b n - a ^ n = atLeastOneDimerRhs a b n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      unfold atLeastOneDimerRhs
      rw [coloredMDTilingCount_one, pow_one, Nat.sub_self,
        coloredMDTilingCountInt_of_neg a b (show ((1 : ℕ) : ℤ) - 2 < 0 by omega),
        show Finset.Icc 3 1 = ∅ by decide]
      simp
    | 2 =>
      unfold atLeastOneDimerRhs
      rw [coloredMDTilingCount_two,
        show ((2 : ℕ) : ℤ) - 2 = (0 : ℕ) by omega, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_zero, show Finset.Icc 3 2 = ∅ by decide]
      simp
    | 3 =>
      unfold atLeastOneDimerRhs
      rw [coloredMDTilingCount_three,
        show ((3 : ℕ) : ℤ) - 2 = (1 : ℕ) by omega, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_one, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
        coloredMDTilingCountInt_of_neg a b (show ((3 : ℕ) : ℤ) - (3 : ℕ) - 1 < 0 by omega)]
      simp only [show 3 - 2 = 1 from rfl, pow_one, Nat.sub_self, coloredMDTilingCount_zero,
        pow_zero, mul_zero, add_zero]
      rw [show a ^ 3 + 3 * a * b = 3 * a * b + a ^ 3 by ring, Nat.add_sub_cancel]
      ring
    | m + 4 =>
      have hle := pow_le_coloredMDTilingCount a b (m + 3)
      have hih := ih (m + 3) (by omega) (by omega)
      rw [atLeastOneDimerRhs_step, ← hih, coloredMDTilingCount_add_four,
        show a ^ (m + 4) = a * a ^ (m + 3) by rw [pow_succ'],
        add_assoc (a * coloredMDTilingCount a b (m + 3)),
        add_assoc (a * coloredMDTilingCount a b (m + 3)),
        Nat.sub_add_comm (Nat.mul_le_mul_left a hle), ← Nat.mul_sub]
      ring

/-- Pure natural-number form of Theorem 6 for `3 ≤ n` (dropping the `k = n` term $h_{-1}^{a,b} = 0$
from the second sum). -/
theorem coloredMDTilingCount_sub_pow_of_three_le (a b : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    coloredMDTilingCount a b n - a ^ n =
      b * coloredMDTilingCount a b (n - 2) +
        2 * b * ∑ k ∈ Finset.Icc 3 n, a ^ (k - 2) * coloredMDTilingCount a b (n - k) +
        b ^ 2 * ∑ k ∈ Finset.Icc 3 (n - 1),
          a ^ (k - 3) * coloredMDTilingCount a b (n - k - 1) := by
  rw [coloredMDTilingCount_sub_pow a b (by omega),
    show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, coloredMDTilingCountInt_ofNat]
  congr 1
  have hIcc : Finset.Icc 3 n = insert n (Finset.Icc 3 (n - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp; omega),
    coloredMDTilingCountInt_of_neg a b (show (n : ℤ) - n - 1 < 0 by omega),
    mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [show (n : ℤ) - k - 1 = ((n - k - 1 : ℕ) : ℤ) by omega, coloredMDTilingCountInt_ofNat]

/-- Specialization of Theorem 6 to $a = b = 1$ for shifted tetranacci numbers (`1 ≤ n`):
$Q_{n+3} - 1 = Q_{n+1} + 2 \sum_{k=3}^n Q_{n+3-k} + \sum_{k=3}^{n-1} Q_{n+2-k}$. -/
theorem tetranacci_add_three_sub_one {n : ℕ} (hn : 1 ≤ n) :
    tetranacci (n + 3) - 1 =
      tetranacci (n + 1) +
        2 * ∑ k ∈ Finset.Icc 3 n, tetranacci (n + 3 - k) +
        ∑ k ∈ Finset.Icc 3 (n - 1), tetranacci (n + 2 - k) := by
  by_cases hn3 : 3 ≤ n
  · have h := coloredMDTilingCount_sub_pow_of_three_le 1 1 hn3
    rw [coloredMDTilingCount_one_one_eq_tetranacci, coloredMDTilingCount_one_one_eq_tetranacci,
      one_pow, show n - 2 + 3 = n + 1 by omega] at h
    simp only [one_pow, one_mul, mul_one, coloredMDTilingCount_one_one_eq_tetranacci] at h
    have hs1 : ∑ k ∈ Finset.Icc 3 n, tetranacci (n - k + 3) =
        ∑ k ∈ Finset.Icc 3 n, tetranacci (n + 3 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [show n - k + 3 = n + 3 - k by omega]
    have hs2 : ∑ k ∈ Finset.Icc 3 (n - 1), tetranacci (n - k - 1 + 3) =
        ∑ k ∈ Finset.Icc 3 (n - 1), tetranacci (n + 2 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [show n - k - 1 + 3 = n + 2 - k by omega]
    rw [h, hs1, hs2]
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · rw [show 1 + 3 = 4 from rfl, show 1 + 1 = 2 from rfl,
        show Finset.Icc 3 1 = ∅ by decide, show Finset.Icc 3 0 = ∅ by decide]
      simp
    · rw [show 2 + 3 = 5 from rfl, show 2 + 1 = 3 from rfl,
        show Finset.Icc 3 2 = ∅ by decide, show Finset.Icc 3 1 = ∅ by decide]
      simp

/-! ### 7. Theorem 7: Tilings Containing at Least One Monomer and Line 1200 Erratum -/

private def evenMonomerSum (a b n : ℕ) : ℕ :=
  a * ∑ k ∈ Finset.range (n + 1),
    b ^ k * coloredMDTilingCountInt a b (2 * (n : ℤ) - 2 * k - 1) * Nat.fib (k + 2)

private def oddMonomerSum (a b n : ℕ) : ℕ :=
  a * ∑ k ∈ Finset.range (n + 1),
    b ^ k * coloredMDTilingCountInt a b (2 * (n : ℤ) - 2 * k - 2) * Nat.fib (k + 2)

private lemma oddMonomerSum_add_two (a b m : ℕ) :
    oddMonomerSum a b (m + 2) =
      a * coloredMDTilingCount a b (2 * m + 2) +
        b * oddMonomerSum a b (m + 1) +
        a * b * coloredMDTilingCount a b (2 * m) +
        b ^ 2 * oddMonomerSum a b m := by
  unfold oddMonomerSum
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero,
    show 2 * ((m + 2 : ℕ) : ℤ) - 2 = ((2 * m + 2 : ℕ) : ℤ) by omega,
    coloredMDTilingCountInt_ofNat, show Nat.fib 2 = 1 from rfl, mul_one]
  have hfib : ∀ j ∈ Finset.range (m + 2),
      b ^ (j + 1) * coloredMDTilingCountInt a b (2 * ((m + 2 : ℕ) : ℤ) - 2 * (j + 1 : ℕ) - 2) *
        Nat.fib (j + 1 + 2) =
      b * (b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 2) *
          Nat.fib (j + 2)) +
        b * (b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 2) *
          Nat.fib (j + 1)) := by
    intro j _
    rw [show 2 * ((m + 2 : ℕ) : ℤ) - 2 * (j + 1 : ℕ) - 2 =
        2 * ((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) - 2 by omega,
      show j + 1 + 2 = (j + 1) + 2 by omega, Nat.fib_add_two (n := j + 1), pow_succ']
    ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add, mul_add]
  have htail : a * (b * ∑ j ∈ Finset.range (m + 2),
      b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 2) *
        Nat.fib (j + 1)) =
      a * b * coloredMDTilingCount a b (2 * m) +
        b ^ 2 * (a * ∑ i ∈ Finset.range (m + 1),
          b ^ i * coloredMDTilingCountInt a b (2 * (m : ℤ) - 2 * i - 2) * Nat.fib (i + 2)) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero,
      show 2 * ((m + 1 : ℕ) : ℤ) - 2 = ((2 * m : ℕ) : ℤ) by omega,
      coloredMDTilingCountInt_ofNat]
    have hshift : ∀ i ∈ Finset.range (m + 1),
        b ^ (i + 1) * coloredMDTilingCountInt a b
            (2 * ((m + 1 : ℕ) : ℤ) - 2 * (i + 1 : ℕ) - 2) * Nat.fib (i + 1 + 1) =
          b * (b ^ i * coloredMDTilingCountInt a b (2 * (m : ℤ) - 2 * i - 2) *
            Nat.fib (i + 2)) := by
      intro i _
      rw [show 2 * ((m + 1 : ℕ) : ℤ) - 2 * (i + 1 : ℕ) - 2 =
          2 * (m : ℤ) - 2 * (i : ℤ) - 2 by omega, pow_succ']
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, show Nat.fib 1 = 1 from rfl]
    ring
  rw [htail]
  ring

private lemma evenMonomerSum_add_two (a b m : ℕ) :
    evenMonomerSum a b (m + 2) =
      a * coloredMDTilingCount a b (2 * m + 3) +
        b * evenMonomerSum a b (m + 1) +
        a * b * coloredMDTilingCount a b (2 * m + 1) +
        b ^ 2 * evenMonomerSum a b m := by
  unfold evenMonomerSum
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero,
    show 2 * ((m + 2 : ℕ) : ℤ) - 1 = ((2 * m + 3 : ℕ) : ℤ) by omega,
    coloredMDTilingCountInt_ofNat, show Nat.fib 2 = 1 from rfl, mul_one]
  have hfib : ∀ j ∈ Finset.range (m + 2),
      b ^ (j + 1) * coloredMDTilingCountInt a b (2 * ((m + 2 : ℕ) : ℤ) - 2 * (j + 1 : ℕ) - 1) *
        Nat.fib (j + 1 + 2) =
      b * (b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 1) *
          Nat.fib (j + 2)) +
        b * (b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 1) *
          Nat.fib (j + 1)) := by
    intro j _
    rw [show 2 * ((m + 2 : ℕ) : ℤ) - 2 * (j + 1 : ℕ) - 1 =
        2 * ((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) - 1 by omega,
      show j + 1 + 2 = (j + 1) + 2 by omega, Nat.fib_add_two (n := j + 1), pow_succ']
    ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add, mul_add]
  have htail : a * (b * ∑ j ∈ Finset.range (m + 2),
      b ^ j * coloredMDTilingCountInt a b (2 * ((m + 1 : ℕ) : ℤ) - 2 * j - 1) *
        Nat.fib (j + 1)) =
      a * b * coloredMDTilingCount a b (2 * m + 1) +
        b ^ 2 * (a * ∑ i ∈ Finset.range (m + 1),
          b ^ i * coloredMDTilingCountInt a b (2 * (m : ℤ) - 2 * i - 1) * Nat.fib (i + 2)) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero,
      show 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega,
      coloredMDTilingCountInt_ofNat]
    have hshift : ∀ i ∈ Finset.range (m + 1),
        b ^ (i + 1) * coloredMDTilingCountInt a b
            (2 * ((m + 1 : ℕ) : ℤ) - 2 * (i + 1 : ℕ) - 1) * Nat.fib (i + 1 + 1) =
          b * (b ^ i * coloredMDTilingCountInt a b (2 * (m : ℤ) - 2 * i - 1) *
            Nat.fib (i + 2)) := by
      intro i _
      rw [show 2 * ((m + 1 : ℕ) : ℤ) - 2 * (i + 1 : ℕ) - 1 =
          2 * (m : ℤ) - 2 * (i : ℤ) - 1 by omega, pow_succ']
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, show Nat.fib 1 = 1 from rfl]
    ring
  rw [htail]
  ring

private lemma coloredMDTilingCount_two_mul_eq_add_evenMonomerSum (a b n : ℕ) :
    coloredMDTilingCount a b (2 * n) = b ^ n * Nat.fib (n + 1) + evenMonomerSum a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      unfold evenMonomerSum
      simp [coloredMDTilingCountInt_of_neg]
    | 1 =>
      unfold evenMonomerSum
      rw [show 2 * 1 = 2 from rfl, coloredMDTilingCount_two, pow_one,
        show Nat.fib 2 = 1 from rfl, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      simp only [zero_add, pow_zero, one_mul, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero,
        show Nat.fib 2 = 1 from rfl, mul_one]
      rw [show (2 : ℤ) - 1 = (1 : ℕ) by omega, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_one, coloredMDTilingCountInt_of_neg a b (by omega), mul_zero]
      ring
    | m + 2 =>
      rw [evenMonomerSum_add_two, ← add_assoc, ← add_assoc, ← add_assoc,
        show 2 * (m + 2) = 2 * m + 4 by omega, coloredMDTilingCount_add_four,
        show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1),
        show m + 1 + 1 = m + 2 by omega,
        show b ^ (m + 2) * (Nat.fib (m + 1) + Nat.fib (m + 2)) =
          b * (b ^ (m + 1) * Nat.fib (m + 2)) + b ^ 2 * (b ^ m * Nat.fib (m + 1)) by
            rw [show m + 2 = (m + 1) + 1 by omega, pow_succ', show m + 1 = m + 1 from rfl,
              pow_succ']; ring]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [show 2 * (m + 1) = 2 * m + 2 by omega] at ih1
      rw [ih1, ih0]
      ring

/-- **Theorem 7, Eq. (4.3)**: enumeration of colored monomer-dimer tilings of $H_{2n}$ containing
at least one monomer:
$h_{2n}^{a,b} - b^n F_{n+1} = a \sum_{k=0}^{n} b^k h_{2n-2k-1}^{a,b} F_{k+2}$. -/
theorem coloredMDTilingCount_two_mul_sub_pow_mul_fib (a b n : ℕ) :
    coloredMDTilingCount a b (2 * n) - b ^ n * Nat.fib (n + 1) =
      a * ∑ k ∈ Finset.range (n + 1),
        b ^ k * coloredMDTilingCountInt a b (2 * (n : ℤ) - 2 * k - 1) * Nat.fib (k + 2) := by
  rw [coloredMDTilingCount_two_mul_eq_add_evenMonomerSum, Nat.add_sub_cancel_left]
  rfl

/-- **Theorem 7, Eq. (4.4) (extended range form)**: for all `n : ℕ`,
$h_{2n-1}^{a,b} = a \sum_{k=0}^{n} b^k h_{2n-2k-2}^{a,b} F_{k+2}$ (with $h_{-1}^{a,b} =
h_{-2}^{a,b} = 0$). -/
theorem coloredMDTilingCount_two_mul_sub_one_eq_sum_int (a b n : ℕ) :
    coloredMDTilingCountInt a b (2 * (n : ℤ) - 1) =
      a * ∑ k ∈ Finset.range (n + 1),
        b ^ k * coloredMDTilingCountInt a b (2 * (n : ℤ) - 2 * k - 2) * Nat.fib (k + 2) := by
  change coloredMDTilingCountInt a b (2 * (n : ℤ) - 1) = oddMonomerSum a b n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      unfold oddMonomerSum
      simp [coloredMDTilingCountInt_of_neg]
    | 1 =>
      unfold oddMonomerSum
      rw [show 2 * ((1 : ℕ) : ℤ) - 1 = (1 : ℕ) by omega, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_one, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      simp only [zero_add, pow_zero, one_mul, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero,
        show Nat.fib 2 = 1 from rfl, mul_one]
      rw [show (2 : ℤ) - 2 = (0 : ℕ) by omega, coloredMDTilingCountInt_ofNat,
        coloredMDTilingCount_zero, coloredMDTilingCountInt_of_neg a b (by omega), mul_zero]
      ring
    | m + 2 =>
      rw [oddMonomerSum_add_two, ← ih (m + 1) (by omega), ← ih m (by omega),
        coloredMDTilingCountInt_recurrence_of_one_le a b (z := 2 * ((m + 2 : ℕ) : ℤ) - 1)
          (by omega),
        show 2 * ((m + 2 : ℕ) : ℤ) - 1 - 1 = ((2 * m + 2 : ℕ) : ℤ) by omega,
        show 2 * ((m + 2 : ℕ) : ℤ) - 1 - 2 = 2 * ((m + 1 : ℕ) : ℤ) - 1 by omega,
        show 2 * ((m + 2 : ℕ) : ℤ) - 1 - 3 = ((2 * m : ℕ) : ℤ) by omega,
        show 2 * ((m + 2 : ℕ) : ℤ) - 1 - 4 = 2 * (m : ℤ) - 1 by omega,
        coloredMDTilingCountInt_ofNat, coloredMDTilingCountInt_ofNat]

/-- **Theorem 7, Eq. (4.4) (repaired natural-number form for `1 ≤ n`)**:
$h_{2n-1}^{a,b} = a \sum_{k=0}^{n-1} b^k h_{2n-2k-2}^{a,b} F_{k+2}$. -/
theorem coloredMDTilingCount_two_mul_sub_one (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coloredMDTilingCount a b (2 * n - 1) =
      a * ∑ k ∈ Finset.range n,
        b ^ k * coloredMDTilingCount a b (2 * n - 2 * k - 2) * Nat.fib (k + 2) := by
  have h := coloredMDTilingCount_two_mul_sub_one_eq_sum_int a b n
  rw [show 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) by omega, coloredMDTilingCountInt_ofNat] at h
  have hn1 : n = (n - 1) + 1 := by omega
  have hrange : Finset.range ((n - 1) + 1) = Finset.range n := by
    congr 1
    omega
  conv_lhs =>
    rw [h, hn1, Finset.sum_range_succ,
      show 2 * (((n - 1) + 1 : ℕ) : ℤ) - 2 * (((n - 1) + 1 : ℕ) : ℤ) - 2 = (-2 : ℤ) by omega,
      coloredMDTilingCountInt_of_neg a b (by omega), mul_zero, zero_mul, Nat.add_zero]
  congr 1
  refine Finset.sum_congr hrange fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show 2 * (((n - 1) + 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 2 = ((2 * n - 2 * k - 2 : ℕ) : ℤ) by omega,
    coloredMDTilingCountInt_ofNat]

/-- Disproof of the unshifted sum printed in Theorem 7, Eq. (4.4) (line 1200 of
`arXiv:2203.11761v1`): at `a = 1`, `b = 1`, `n = 2`, the left-hand side is
`coloredMDTilingCount 1 1 3 = 4`, whereas the printed sum evaluates to `1`. -/
theorem not_coloredMDTilingCount_two_mul_sub_one_eq_paper_sum :
    ¬ (∀ a b n : ℕ, 1 ≤ n →
        coloredMDTilingCount a b (2 * n - 1) =
          a * ∑ k ∈ Finset.range (n + 1),
            b ^ k * coloredMDTilingCountInt a b ((n : ℤ) - 2 * k - 1) * Nat.fib (k + 2)) := by
  intro h
  have h2 := h 1 1 2 (by omega)
  rw [show 2 * 2 - 1 = 3 from rfl, coloredMDTilingCount_three] at h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_pow, one_mul,
    zero_add] at h2
  rw [show ((2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1 = (1 : ℕ) by omega,
    coloredMDTilingCountInt_ofNat, coloredMDTilingCount_one,
    coloredMDTilingCountInt_of_neg 1 1 (show ((2 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) - 1 < 0 by omega),
    coloredMDTilingCountInt_of_neg 1 1 (show ((2 : ℕ) : ℤ) - 2 * ((2 : ℕ) : ℤ) - 1 < 0 by omega)]
    at h2
  simp at h2

end Papers.arxiv_2203_11761
