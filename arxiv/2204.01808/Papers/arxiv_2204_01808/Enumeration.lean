module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Liu and Jingzhou Na,
   "A Generalized Hamming Distance of Sequence Patterns", arXiv:2204.01808 (v2),
   https://arxiv.org/abs/2204.01808. Original paper copyright (c) 2022 Pengyu Liu and
   Jingzhou Na, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2204_01808.Patterns

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Enumeration of Sequence Patterns

Formalizes Section 2.2 (lines 134–192) of Pengyu Liu and Jingzhou Na, *"A Generalized Hamming
Distance of Sequence Patterns"*, `arXiv:2204.01808v2`: the Arndt–Sloane alternating-sum formula
for standard sequences, the Burnside orbit-counting enumeration over permutations stratified by
deranged-symbol count, the level-2 closed form `2^(n - 1)`, the Bell specialization at `n = ℓ`,
and Dobiński's formula.

## Main declarations

- `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_alternating_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_alternating_sum_real`: Arndt–Sloane
  alternating-sum formulas for $|Q^*_{n,\ell}|$ and $|\mathcal{T}_{n,\ell}|$ when $1 \le n$.
- `Papers.arxiv_2204_01808.seqFixedBy`, `Papers.arxiv_2204_01808.seqFixedBy_def`,
  `Papers.arxiv_2204_01808.mem_seqFixedBy_iff`,
  `Papers.arxiv_2204_01808.mem_seqFixedBy_iff_forall`,
  `Papers.arxiv_2204_01808.seqFixedBy_one`, `Papers.arxiv_2204_01808.card_seqFixedBy_one`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_eq_card_fixedBy`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_eq_fixedPointCount_pow`,
  `Papers.arxiv_2204_01808.card_seqPattern_mul_factorial_eq_sum_card_seqFixedBy`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_card_seqFixedBy_div`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_card_seqFixedBy_div_real`: fixed-sequence
  finsets $\mathcal{Q}_{n,\ell}^{\phi}$ and Burnside's orbit-counting identity.
- `Papers.arxiv_2204_01808.permDerangeFinset`,
  `Papers.arxiv_2204_01808.permDerangeFinset_def`,
  `Papers.arxiv_2204_01808.mem_permDerangeFinset_iff`,
  `Papers.arxiv_2204_01808.permDerangeFinset_zero`,
  `Papers.arxiv_2204_01808.permDerangeFinset_one`,
  `Papers.arxiv_2204_01808.permDerangeFinset_eq_empty_of_lt`,
  `Papers.arxiv_2204_01808.permDerangeFinset_eq_rencontres`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_choose_mul_numDerangements`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_choose_mul_factorial_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_factorial_div_mul_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_factorial_div_mul_altSum_real`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_of_mem_permDerangeFinset`: permutations $S_{\ell|m}$
  deranging exactly $m$ symbols, their alternating-sum enumeration, and fixed-sequence counts
  $(\ell-m)^n$.
- `Papers.arxiv_2204_01808.sum_card_seqFixedBy_eq_of_charZero`,
  `Papers.arxiv_2204_01808.sum_card_seqFixedBy_eq_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_pow_div_add_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_pow_div_add_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_two`:
  total fixed-sequence sum over $S_\ell$, orbit-counting enumeration of $|\mathcal{T}_{n,\ell}|$,
  and the specialization $|\mathcal{T}_{n,2}| = 2^{n - 1}$ for $1 \le n$.
- `Papers.arxiv_2204_01808.bell_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.bell_eq_alternating_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_range_mul_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.bell_eq_sum_range_mul_altSum_of_le`,
  `Papers.arxiv_2204_01808.summable_pow_div_factorial_nat`,
  `Papers.arxiv_2204_01808.bell_eq_exp_inv_mul_tsum`,
  `Papers.arxiv_2204_01808.card_seqPattern_three_two`,
  `Papers.arxiv_2204_01808.card_seqPattern_three_three`,
  `Papers.arxiv_2204_01808.exists_mem_permDerangeFinset_three_two`: Bell specialization at
  `n = ℓ`, equivalence with Dobiński's series, and concrete sanity checks.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.01808v2`):

- Section 2.2, Theorem  / Formula `\eqref{enum2}` (lines 134–141):
  `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_alternating_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_alternating_sum_real`.
- Section 2.2, Orbit-counting lemma `\eqref{oct}` (lines 158–163):
  `Papers.arxiv_2204_01808.seqFixedBy`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_eq_card_fixedBy`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_eq_fixedPointCount_pow`,
  `Papers.arxiv_2204_01808.card_seqPattern_mul_factorial_eq_sum_card_seqFixedBy`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_card_seqFixedBy_div`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_card_seqFixedBy_div_real`.
- Section 2.2, Permutations $S_{\ell|m}$ and Formula `\eqref{derangem}` (lines 167–176):
  `Papers.arxiv_2204_01808.permDerangeFinset`,
  `Papers.arxiv_2204_01808.permDerangeFinset_eq_rencontres`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_choose_mul_numDerangements`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_choose_mul_factorial_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_factorial_div_mul_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.card_permDerangeFinset_eq_factorial_div_mul_altSum_real`,
  `Papers.arxiv_2204_01808.card_seqFixedBy_of_mem_permDerangeFinset`.
- Section 2.2, Formula `\eqref{eq}` and Theorem  / Formula `\eqref{enum}`
  (lines 147–155, 177–186):
  `Papers.arxiv_2204_01808.sum_card_seqFixedBy_eq_of_charZero`,
  `Papers.arxiv_2204_01808.sum_card_seqFixedBy_eq_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_pow_div_add_sum_of_charZero`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_pow_div_add_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_two`.
- Section 2.2, Bell specialization and Dobiński remark (lines 189–192):
  `Papers.arxiv_2204_01808.bell_eq_alternating_sum_of_charZero`,
  `Papers.arxiv_2204_01808.bell_eq_alternating_sum_real`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_range_mul_altSum_of_charZero`,
  `Papers.arxiv_2204_01808.bell_eq_sum_range_mul_altSum_of_le`,
  `Papers.arxiv_2204_01808.summable_pow_div_factorial_nat`,
  `Papers.arxiv_2204_01808.bell_eq_exp_inv_mul_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01808

open scoped Finset Papers.arxiv_2204_01808

/-! ### Arndt–Sloane alternating-sum formula -/

private lemma stirlingSecond_eq_div_alternating_sum (K : Type*) [Field K] [CharZero K]
    (n m : ℕ) :
    (Nat.stirlingSecond n m : K) =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ i / (i.factorial : K) * ((m - i : ℕ) : K) ^ n / ((m - i).factorial : K) := by
  have hcast :
      ((m.factorial * Nat.stirlingSecond n m : ℕ) : K) =
        ∑ j ∈ Finset.range (m + 1), (-1 : K) ^ (m - j) * (m.choose j : K) * (j : K) ^ n := by
    have hz := congrArg (Int.cast (R := K))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n m)
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one] using hz
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.cast_mul] at hcast
  have hdiv :
      (Nat.stirlingSecond n m : K) =
        (∑ j ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - j) * (m.choose j : K) * (j : K) ^ n) / (m.factorial : K) := by
    exact (eq_div_iff hm0).2 (mul_comm (Nat.stirlingSecond n m : K) (m.factorial : K) ▸ hcast)
  rw [hdiv, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsub : m + 1 - 1 - i = m - i := by omega
  have hsub2 : m - (m - i) = i := Nat.sub_sub_self him
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hmi0 : ((m - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
  have hfac :
      (m.choose i : K) * (i.factorial : K) * ((m - i).factorial : K) = (m.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  rw [hsub, hsub2, Nat.choose_symm him]
  field_simp [hm0, hi0, hmi0]
  rw [← hfac]
  ring

/-- Over any characteristic-zero field `K`, for `1 ≤ n`, the number of standard length-`n`
level-`ℓ` sequences $|Q^*_{n,\ell}|$ equals the Arndt–Sloane alternating sum
$\sum_{m=1}^{\ell} \sum_{i=0}^{m} \frac{(-1)^i}{i!} \frac{(m-i)^n}{(m-i)!}$. -/
theorem card_standardSeqFinset_eq_alternating_sum_of_charZero
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ((standardSeqFinset n ℓ).card : K) =
      ∑ m ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ i / (i.factorial : K) * ((m - i : ℕ) : K) ^ n / ((m - i).factorial : K) := by
  rw [card_standardSeqFinset_eq_sum_Icc_stirlingSecond hn ℓ, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ stirlingSecond_eq_div_alternating_sum K n m

/-- In `ℝ`, for `1 ≤ n`, the number of standard length-`n` level-`ℓ` sequences $|Q^*_{n,\ell}|$
equals the Arndt–Sloane alternating sum
$\sum_{m=1}^{\ell} \sum_{i=0}^{m} \frac{(-1)^i}{i!} \frac{(m-i)^n}{(m-i)!}$. -/
theorem card_standardSeqFinset_eq_alternating_sum_real {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ((standardSeqFinset n ℓ).card : ℝ) =
      ∑ m ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i / (i.factorial : ℝ) * ((m - i : ℕ) : ℝ) ^ n / ((m - i).factorial : ℝ) :=
  card_standardSeqFinset_eq_alternating_sum_of_charZero hn ℓ

/-- Over any characteristic-zero field `K`, for `1 ≤ n`, the number of length-`n` level-`ℓ`
sequence patterns $|\mathcal{T}_{n,\ell}|$ equals the Arndt–Sloane alternating sum
$\sum_{m=1}^{\ell} \sum_{i=0}^{m} \frac{(-1)^i}{i!} \frac{(m-i)^n}{(m-i)!}$. -/
theorem card_seqPattern_eq_alternating_sum_of_charZero
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : K) =
      ∑ m ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ i / (i.factorial : K) * ((m - i : ℕ) : K) ^ n / ((m - i).factorial : K) := by
  rw [card_seqPattern_eq_card_standardSeqFinset]
  exact card_standardSeqFinset_eq_alternating_sum_of_charZero hn ℓ

/-- In `ℝ`, for `1 ≤ n`, the number of length-`n` level-`ℓ` sequence patterns
$|\mathcal{T}_{n,\ell}|$ equals the Arndt–Sloane alternating sum
$\sum_{m=1}^{\ell} \sum_{i=0}^{m} \frac{(-1)^i}{i!} \frac{(m-i)^n}{(m-i)!}$. -/
theorem card_seqPattern_eq_alternating_sum_real {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : ℝ) =
      ∑ m ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i / (i.factorial : ℝ) * ((m - i : ℕ) : ℝ) ^ n / ((m - i).factorial : ℝ) :=
  card_seqPattern_eq_alternating_sum_of_charZero hn ℓ

/-! ### Fixed-sequence sets and the orbit-counting lemma -/

/-- The finset $\mathcal{Q}_{n,\ell}^{\phi}$ of length-`n` level-`ℓ` sequences fixed pointwise
by a symbol permutation `φ : Equiv.Perm (Fin ℓ)`. -/
def seqFixedBy (n ℓ : ℕ) (φ : Equiv.Perm (Fin ℓ)) : Finset (Fin n → Fin ℓ) :=
  Finset.univ.filter (fun q ↦ φ • q = q)

/-- Definitional unfolding of `seqFixedBy`. -/
theorem seqFixedBy_def (n ℓ : ℕ) (φ : Equiv.Perm (Fin ℓ)) :
    seqFixedBy n ℓ φ = Finset.univ.filter (fun q ↦ φ • q = q) :=
  rfl

/-- Membership characterization for `seqFixedBy`. -/
@[simp, grind =]
theorem mem_seqFixedBy_iff {n ℓ : ℕ} {φ : Equiv.Perm (Fin ℓ)} {q : Fin n → Fin ℓ} :
    q ∈ seqFixedBy n ℓ φ ↔ φ • q = q := by
  simp [seqFixedBy_def]

/-- Coordinatewise characterization of membership in `seqFixedBy n ℓ φ`. -/
theorem mem_seqFixedBy_iff_forall {n ℓ : ℕ} {φ : Equiv.Perm (Fin ℓ)} {q : Fin n → Fin ℓ} :
    q ∈ seqFixedBy n ℓ φ ↔ ∀ i : Fin n, φ (q i) = q i := by
  simp [funext_iff, Pi.smul_apply, Equiv.Perm.smul_def]

/-- The identity permutation fixes all length-`n` level-`ℓ` sequences. -/
@[simp]
theorem seqFixedBy_one (n ℓ : ℕ) : seqFixedBy n ℓ 1 = Finset.univ := by
  ext q
  simp

/-- The identity permutation fixes $\ell^n$ length-`n` level-`ℓ` sequences. -/
theorem card_seqFixedBy_one (n ℓ : ℕ) : (seqFixedBy n ℓ 1).card = ℓ ^ n := by
  simp

/-- The cardinality of `seqFixedBy n ℓ φ` coincides with `Fintype.card` of
`MulAction.fixedBy (Fin n → Fin ℓ) φ`. -/
theorem card_seqFixedBy_eq_card_fixedBy (n ℓ : ℕ) (φ : Equiv.Perm (Fin ℓ))
    [Fintype (MulAction.fixedBy (Fin n → Fin ℓ) φ)] :
    (seqFixedBy n ℓ φ).card = Fintype.card (MulAction.fixedBy (Fin n → Fin ℓ) φ) := by
  rw [seqFixedBy_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ MulAction.mem_fixedBy.symm)

private def seqFixedBySubtypeEquivPi (n ℓ : ℕ) (φ : Equiv.Perm (Fin ℓ)) :
    {q : Fin n → Fin ℓ // φ • q = q} ≃ (Fin n → φ.fixedPointFinset) where
  toFun q i := ⟨q.1 i, Equiv.Perm.mem_fixedPointFinset_iff.2 (by
    have h := congrFun q.2 i
    simpa [Pi.smul_apply, Equiv.Perm.smul_def] using h)⟩
  invFun f := ⟨fun i ↦ (f i).1, funext fun i ↦ by
    simpa [Pi.smul_apply, Equiv.Perm.smul_def] using
      Equiv.Perm.mem_fixedPointFinset_iff.1 (f i).2⟩
  left_inv q := by ext i; rfl
  right_inv f := by ext i; rfl

/-- The number of sequences fixed by `φ : Equiv.Perm (Fin ℓ)` equals
`φ.fixedPointCount ^ n`. -/
theorem card_seqFixedBy_eq_fixedPointCount_pow (n ℓ : ℕ) (φ : Equiv.Perm (Fin ℓ)) :
    (seqFixedBy n ℓ φ).card = φ.fixedPointCount ^ n := by
  rw [seqFixedBy_def, ← Fintype.card_subtype,
    Fintype.card_congr (seqFixedBySubtypeEquivPi n ℓ φ), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Equiv.Perm.fixedPointCount_def]

/-- Burnside's orbit-counting identity in `ℕ`:
`Fintype.card (SeqPattern n ℓ) * ℓ.factorial = ∑ φ : Equiv.Perm (Fin ℓ), (seqFixedBy n ℓ φ).card`.
-/
theorem card_seqPattern_mul_factorial_eq_sum_card_seqFixedBy (n ℓ : ℕ) :
    Fintype.card (SeqPattern n ℓ) * ℓ.factorial =
      ∑ φ : Equiv.Perm (Fin ℓ), (seqFixedBy n ℓ φ).card := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := Equiv.Perm (Fin ℓ)) (X := Fin n → Fin ℓ)
  have hsum :
      ∑ φ : Equiv.Perm (Fin ℓ), Fintype.card (MulAction.fixedBy (Fin n → Fin ℓ) φ) =
        ∑ φ : Equiv.Perm (Fin ℓ), (seqFixedBy n ℓ φ).card :=
    Finset.sum_congr rfl fun φ _ ↦ (card_seqFixedBy_eq_card_fixedBy n ℓ φ).symm
  have hcard_perm : Fintype.card (Equiv.Perm (Fin ℓ)) = ℓ.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hcard_orb :
      Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)) =
        Fintype.card (SeqPattern n ℓ) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hsum, hcard_perm, hcard_orb] at hburn
  exact hburn.symm

/-- Orbit-counting lemma over any characteristic-zero field `K`:
$|\mathcal{T}_{n,\ell}| = \frac{1}{|S_\ell|} \sum_{\phi \in S_\ell} |\mathcal{Q}_{n,\ell}^{\phi}|$.
-/
theorem card_seqPattern_eq_sum_card_seqFixedBy_div {K : Type*} [Field K] [CharZero K] (n ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : K) =
      (∑ φ : Equiv.Perm (Fin ℓ), ((seqFixedBy n ℓ φ).card : K)) / (ℓ.factorial : K) := by
  have hℓ0 : (ℓ.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  refine (eq_div_iff hℓ0).2 ?_
  exact_mod_cast card_seqPattern_mul_factorial_eq_sum_card_seqFixedBy n ℓ

/-- Orbit-counting lemma in `ℝ`:
$|\mathcal{T}_{n,\ell}| = \frac{1}{|S_\ell|} \sum_{\phi \in S_\ell} |\mathcal{Q}_{n,\ell}^{\phi}|$.
-/
theorem card_seqPattern_eq_sum_card_seqFixedBy_div_real (n ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : ℝ) =
      (∑ φ : Equiv.Perm (Fin ℓ), ((seqFixedBy n ℓ φ).card : ℝ)) / (ℓ.factorial : ℝ) :=
  card_seqPattern_eq_sum_card_seqFixedBy_div n ℓ

/-! ### Permutations deranging `m` symbols -/

/-- The finset $S_{\ell|m} \subset S_\ell$ of permutations of `Fin ℓ` whose support has
cardinality `m` (deranging exactly `m` symbols). -/
def permDerangeFinset (ℓ m : ℕ) : Finset (Equiv.Perm (Fin ℓ)) :=
  Finset.univ.filter (fun φ ↦ φ.support.card = m)

/-- Definitional unfolding of `permDerangeFinset`. -/
theorem permDerangeFinset_def (ℓ m : ℕ) :
    permDerangeFinset ℓ m = Finset.univ.filter (fun φ ↦ φ.support.card = m) :=
  rfl

/-- Membership characterization for `permDerangeFinset`. -/
@[simp, grind =]
theorem mem_permDerangeFinset_iff {ℓ m : ℕ} {φ : Equiv.Perm (Fin ℓ)} :
    φ ∈ permDerangeFinset ℓ m ↔ φ.support.card = m := by
  simp [permDerangeFinset_def]

/-- Only the identity permutation deranges `0` symbols. -/
@[simp]
theorem permDerangeFinset_zero (ℓ : ℕ) : permDerangeFinset ℓ 0 = {1} := by
  ext φ
  simp [Finset.card_eq_zero]

/-- No permutation deranges exactly `1` symbol. -/
@[simp]
theorem permDerangeFinset_one (ℓ : ℕ) : permDerangeFinset ℓ 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  rw [mem_permDerangeFinset_iff] at hφ
  have hsum : φ.fixedPointCount + φ.support.card = ℓ := by
    simpa [Fintype.card_fin] using φ.fixedPointCount_add_card_support
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · omega
  · exact Equiv.Perm.fixedPointCount_ne_sub_one hpos φ (by omega)

/-- If `ℓ < m`, no permutation in `Equiv.Perm (Fin ℓ)` deranges `m` symbols. -/
theorem permDerangeFinset_eq_empty_of_lt {ℓ m : ℕ} (h : ℓ < m) : permDerangeFinset ℓ m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  rw [mem_permDerangeFinset_iff] at hφ
  have hle : φ.support.card ≤ ℓ :=
    (Finset.card_le_univ φ.support).trans_eq (Fintype.card_fin ℓ)
  omega

/-- For `m ≤ ℓ`, permutations deranging `m` symbols coincide with permutations having `ℓ - m`
fixed points (`Equiv.Perm.rencontres (Fin ℓ) (ℓ - m)`). -/
theorem permDerangeFinset_eq_rencontres {ℓ m : ℕ} (hm : m ≤ ℓ) :
    permDerangeFinset ℓ m = Equiv.Perm.rencontres (Fin ℓ) (ℓ - m) := by
  ext φ
  rw [mem_permDerangeFinset_iff, Equiv.Perm.mem_rencontres_iff]
  have hsum : φ.fixedPointCount + φ.support.card = ℓ := by
    simpa [Fintype.card_fin] using φ.fixedPointCount_add_card_support
  omega

/-- For `m ≤ ℓ`, the number of permutations deranging `m` symbols equals
$\binom{\ell}{m} d_m$. -/
theorem card_permDerangeFinset_eq_choose_mul_numDerangements {ℓ m : ℕ} (hm : m ≤ ℓ) :
    (permDerangeFinset ℓ m).card = ℓ.choose m * numDerangements m := by
  rw [permDerangeFinset_eq_rencontres hm,
    Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements, Fintype.card_fin,
    Nat.choose_symm hm, Nat.sub_sub_self hm]

/-- Over any characteristic-zero field `K`, for `m ≤ ℓ` (in particular for $2 \le m \le \ell$),
$|S_{\ell|m}| = \binom{\ell}{m} \left(m! \sum_{i=0}^m \frac{(-1)^i}{i!}\right)$. -/
theorem card_permDerangeFinset_eq_choose_mul_factorial_altSum_of_charZero
    {K : Type*} [Field K] [CharZero K] {ℓ m : ℕ} (hm : m ≤ ℓ) :
    ((permDerangeFinset ℓ m).card : K) =
      (ℓ.choose m : K) *
        ((m.factorial : K) * ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K)) := by
  rw [card_permDerangeFinset_eq_choose_mul_numDerangements hm, Nat.cast_mul,
    Nat.numDerangements_eq_factorial_mul_altSum_of_charZero K m]

/-- Over any characteristic-zero field `K`, for `m ≤ ℓ` (in particular for $2 \le m \le \ell$),
$|S_{\ell|m}| = \frac{\ell!}{(\ell - m)!} \sum_{i=0}^m \frac{(-1)^i}{i!}$. -/
theorem card_permDerangeFinset_eq_factorial_div_mul_altSum_of_charZero
    {K : Type*} [Field K] [CharZero K] {ℓ m : ℕ} (hm : m ≤ ℓ) :
    ((permDerangeFinset ℓ m).card : K) =
      (ℓ.factorial : K) / ((ℓ - m).factorial : K) *
        ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K) := by
  rw [permDerangeFinset_eq_rencontres hm, Nat.card_rencontres_fin,
    Nat.rencontreNumber_eq_factorial_div_mul_altSum_of_charZero K (Nat.sub_le ℓ m),
    Nat.sub_sub_self hm]

/-- In `ℝ`, for `m ≤ ℓ` (in particular for $2 \le m \le \ell$),
$|S_{\ell|m}| = \frac{\ell!}{(\ell - m)!} \sum_{i=0}^m \frac{(-1)^i}{i!}$. -/
theorem card_permDerangeFinset_eq_factorial_div_mul_altSum_real {ℓ m : ℕ} (hm : m ≤ ℓ) :
    ((permDerangeFinset ℓ m).card : ℝ) =
      (ℓ.factorial : ℝ) / ((ℓ - m).factorial : ℝ) *
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) :=
  card_permDerangeFinset_eq_factorial_div_mul_altSum_of_charZero hm

/-- Every permutation `φ ∈ permDerangeFinset ℓ m` fixes $(\ell - m)^n$ length-`n` level-`ℓ`
sequences. -/
theorem card_seqFixedBy_of_mem_permDerangeFinset {n ℓ m : ℕ} {φ : Equiv.Perm (Fin ℓ)}
    (hφ : φ ∈ permDerangeFinset ℓ m) :
    (seqFixedBy n ℓ φ).card = (ℓ - m) ^ n := by
  rw [card_seqFixedBy_eq_fixedPointCount_pow]
  have hsupp : φ.support.card = m := mem_permDerangeFinset_iff.1 hφ
  have hsum : φ.fixedPointCount + φ.support.card = ℓ := by
    simpa [Fintype.card_fin] using φ.fixedPointCount_add_card_support
  rw [show φ.fixedPointCount = ℓ - m by omega]

/-! ### Orbit-counting enumeration of sequence patterns -/

private lemma sum_range_succ_eq_zero_add_Icc_two {K : Type*} [AddCommMonoid K]
    (ℓ : ℕ) (f : ℕ → K) (hf1 : f 1 = 0) :
    ∑ m ∈ Finset.range (ℓ + 1), f m = f 0 + ∑ m ∈ Finset.Icc 2 ℓ, f m := by
  rcases ℓ with _ | ℓ
  · simp
  · rcases ℓ with _ | ℓ
    · simp [Finset.sum_range_succ, hf1]
    · have hrange : Finset.range (ℓ + 3) = insert 0 (insert 1 (Finset.Icc 2 (ℓ + 2))) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (ℓ + 2)) := by simp
      have h1 : (1 : ℕ) ∉ Finset.Icc 2 (ℓ + 2) := by simp
      rw [hrange, Finset.sum_insert h0, Finset.sum_insert h1, hf1, zero_add]

/-- Over any characteristic-zero field `K`, the sum of fixed-sequence counts over $S_\ell$ is
$\sum_{\phi \in S_\ell} |\mathcal{Q}_{n,\ell}^{\phi}| = \ell^n + \ell! \sum_{m=2}^{\ell}
\frac{(\ell - m)^n}{(\ell - m)!} \sum_{i=0}^{m} \frac{(-1)^i}{i!}$. -/
theorem sum_card_seqFixedBy_eq_of_charZero {K : Type*} [Field K] [CharZero K] (n ℓ : ℕ) :
    ∑ φ : Equiv.Perm (Fin ℓ), ((seqFixedBy n ℓ φ).card : K) =
      (ℓ : K) ^ n +
        (ℓ.factorial : K) * ∑ m ∈ Finset.Icc 2 ℓ,
          ((ℓ - m : ℕ) : K) ^ n / ((ℓ - m).factorial : K) *
            ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K) := by
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (Equiv.Perm (Fin ℓ))),
      φ.support.card ∈ Finset.range (ℓ + 1) := fun φ _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.card_le_univ φ.support).trans_eq (Fintype.card_fin ℓ)))
  have hnat :
      ∑ φ : Equiv.Perm (Fin ℓ), (seqFixedBy n ℓ φ).card =
        ∑ m ∈ Finset.range (ℓ + 1), (permDerangeFinset ℓ m).card * (ℓ - m) ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt :
        Finset.univ.filter (fun φ : Equiv.Perm (Fin ℓ) ↦ φ.support.card = m) =
          permDerangeFinset ℓ m := by
      rw [permDerangeFinset_def]
    rw [hfilt]
    calc
      ∑ φ ∈ permDerangeFinset ℓ m, (seqFixedBy n ℓ φ).card
          = ∑ _φ ∈ permDerangeFinset ℓ m, (ℓ - m) ^ n :=
        Finset.sum_congr rfl fun φ hφ ↦ card_seqFixedBy_of_mem_permDerangeFinset hφ
      _ = (permDerangeFinset ℓ m).card * (ℓ - m) ^ n := by
        rw [Finset.sum_const, smul_eq_mul]
  have hcast := congrArg (Nat.cast (R := K)) hnat
  push_cast at hcast
  rw [hcast, sum_range_succ_eq_zero_add_Icc_two ℓ _ (by simp [permDerangeFinset_one])]
  congr 1
  · simp [permDerangeFinset_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmℓ : m ≤ ℓ := (Finset.mem_Icc.1 hm).2
    rw [card_permDerangeFinset_eq_factorial_div_mul_altSum_of_charZero hmℓ]
    ring

/-- In `ℝ`, the sum of fixed-sequence counts over $S_\ell$ is
$\sum_{\phi \in S_\ell} |\mathcal{Q}_{n,\ell}^{\phi}| = \ell^n + \ell! \sum_{m=2}^{\ell}
\frac{(\ell - m)^n}{(\ell - m)!} \sum_{i=0}^{m} \frac{(-1)^i}{i!}$. -/
theorem sum_card_seqFixedBy_eq_real (n ℓ : ℕ) :
    ∑ φ : Equiv.Perm (Fin ℓ), ((seqFixedBy n ℓ φ).card : ℝ) =
      (ℓ : ℝ) ^ n +
        (ℓ.factorial : ℝ) * ∑ m ∈ Finset.Icc 2 ℓ,
          ((ℓ - m : ℕ) : ℝ) ^ n / ((ℓ - m).factorial : ℝ) *
            ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) :=
  sum_card_seqFixedBy_eq_of_charZero n ℓ

/-- Over any characteristic-zero field `K`, the number of length-`n` level-`ℓ` sequence patterns
satisfies
$|\mathcal{T}_{n,\ell}| = \frac{\ell^n}{\ell!} + \sum_{m=2}^{\ell} \frac{(\ell - m)^n}{(\ell - m)!}
\sum_{i=0}^{m} \frac{(-1)^i}{i!}$. -/
theorem card_seqPattern_eq_pow_div_add_sum_of_charZero
    {K : Type*} [Field K] [CharZero K] (n ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : K) =
      (ℓ : K) ^ n / (ℓ.factorial : K) +
        ∑ m ∈ Finset.Icc 2 ℓ,
          ((ℓ - m : ℕ) : K) ^ n / ((ℓ - m).factorial : K) *
            ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K) := by
  have hℓ0 : (ℓ.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  rw [card_seqPattern_eq_sum_card_seqFixedBy_div, sum_card_seqFixedBy_eq_of_charZero, add_div,
    mul_div_cancel_left₀ _ hℓ0]

/-- In `ℝ`, the number of length-`n` level-`ℓ` sequence patterns satisfies
$|\mathcal{T}_{n,\ell}| = \frac{\ell^n}{\ell!} + \sum_{m=2}^{\ell} \frac{(\ell - m)^n}{(\ell - m)!}
\sum_{i=0}^{m} \frac{(-1)^i}{i!}$. -/
theorem card_seqPattern_eq_pow_div_add_sum_real (n ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : ℝ) =
      (ℓ : ℝ) ^ n / (ℓ.factorial : ℝ) +
        ∑ m ∈ Finset.Icc 2 ℓ,
          ((ℓ - m : ℕ) : ℝ) ^ n / ((ℓ - m).factorial : ℝ) *
            ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) :=
  card_seqPattern_eq_pow_div_add_sum_of_charZero n ℓ

/-- For `1 ≤ n`, the number of length-`n` level-`2` sequence patterns equals `2 ^ (n - 1)`. -/
theorem card_seqPattern_two {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SeqPattern n 2) = 2 ^ (n - 1) := by
  have hq := card_seqPattern_eq_pow_div_add_sum_of_charZero (K := ℚ) n 2
  have hIcc : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  rw [hIcc, Finset.sum_singleton] at hq
  have hne : n ≠ 0 := by omega
  have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsimp :
      (Fintype.card (SeqPattern n 2) : ℚ) = ((2 ^ (n - 1) : ℕ) : ℚ) := by
    rw [hq, Nat.sub_self, Nat.cast_zero, zero_pow hne, zero_div, zero_mul, add_zero]
    rw [show (2 : ℕ).factorial = 2 by decide]
    push_cast
    rw [hpow]
    ring
  exact_mod_cast hsimp

/-! ### Bell specialization, Dobiński's formula, and concrete checks -/

/-- Over any characteristic-zero field `K`, specializing the orbit-counting formula at `ℓ = n`
yields the finite alternating-sum identity for the Bell number `n.bell`. -/
theorem bell_eq_alternating_sum_of_charZero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n.bell : K) =
      (n : K) ^ n / (n.factorial : K) +
        ∑ m ∈ Finset.Icc 2 n,
          ((n - m : ℕ) : K) ^ n / ((n - m).factorial : K) *
            ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K) := by
  rw [← card_seqPattern_self n]
  exact card_seqPattern_eq_pow_div_add_sum_of_charZero n n

/-- In `ℝ`, specializing the orbit-counting formula at `ℓ = n` yields the finite alternating-sum
identity for the Bell number `n.bell`. -/
theorem bell_eq_alternating_sum_real (n : ℕ) :
    (n.bell : ℝ) =
      (n : ℝ) ^ n / (n.factorial : ℝ) +
        ∑ m ∈ Finset.Icc 2 n,
          ((n - m : ℕ) : ℝ) ^ n / ((n - m).factorial : ℝ) *
            ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) :=
  bell_eq_alternating_sum_of_charZero n

/-- Over any characteristic-zero field `K`, the orbit-counting enumeration of `SeqPattern n ℓ`
rewrites in Cauchy-product form as
$\sum_{k=0}^{\ell} \frac{k^n}{k!} \sum_{i=0}^{\ell - k} \frac{(-1)^i}{i!}$. -/
theorem card_seqPattern_eq_sum_range_mul_altSum_of_charZero
    {K : Type*} [Field K] [CharZero K] (n ℓ : ℕ) :
    (Fintype.card (SeqPattern n ℓ) : K) =
      ∑ k ∈ Finset.range (ℓ + 1),
        (k : K) ^ n / (k.factorial : K) *
          ∑ i ∈ Finset.range (ℓ - k + 1), (-1 : K) ^ i / (i.factorial : K) := by
  rw [card_seqPattern_eq_pow_div_add_sum_of_charZero]
  have hf1 :
      ((ℓ - 1 : ℕ) : K) ^ n / ((ℓ - 1).factorial : K) *
          ∑ i ∈ Finset.range (1 + 1), (-1 : K) ^ i / (i.factorial : K) = 0 := by
    simp [Finset.sum_range_succ]
  have hsplit := sum_range_succ_eq_zero_add_Icc_two ℓ
    (fun m ↦ ((ℓ - m : ℕ) : K) ^ n / ((ℓ - m).factorial : K) *
      ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ i / (i.factorial : K))
    hf1
  rw [Nat.sub_zero] at hsplit
  have hzero :
      ∑ i ∈ Finset.range (0 + 1), (-1 : K) ^ i / (i.factorial : K) = 1 := by
    simp
  rw [hzero, mul_one] at hsplit
  rw [← hsplit]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmℓ : m ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hidx : ℓ + 1 - 1 - m = ℓ - m := by omega
  have href : ℓ - (ℓ - m) = m := Nat.sub_sub_self hmℓ
  rw [hidx, href]

/-- Over any characteristic-zero field `K`, whenever `n ≤ ℓ`, the `n`-th Bell number equals the
finite Cauchy-product sum
$\sum_{k=0}^{\ell} \frac{k^n}{k!} \sum_{i=0}^{\ell - k} \frac{(-1)^i}{i!}$. -/
theorem bell_eq_sum_range_mul_altSum_of_le
    {K : Type*} [Field K] [CharZero K] {n ℓ : ℕ} (hnℓ : n ≤ ℓ) :
    (n.bell : K) =
      ∑ k ∈ Finset.range (ℓ + 1),
        (k : K) ^ n / (k.factorial : K) *
          ∑ i ∈ Finset.range (ℓ - k + 1), (-1 : K) ^ i / (i.factorial : K) := by
  rw [← card_seqPattern_eq_bell hnℓ]
  exact card_seqPattern_eq_sum_range_mul_altSum_of_charZero n ℓ

private lemma summable_indicator_inv_factorial (j : ℕ) :
    Summable (fun k : ℕ ↦ if j ≤ k then ((k - j).factorial : ℝ)⁻¹ else 0) := by
  rw [← summable_nat_add_iff j]
  have hshift :
      (fun k : ℕ ↦ if j ≤ k + j then ((k + j - j).factorial : ℝ)⁻¹ else 0) =
        fun k : ℕ ↦ (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    ext k
    simp
  rw [hshift]
  exact Real.summable_pow_div_factorial 1

/-- For every `n : ℕ`, the series $\sum_{k=0}^{\infty} \frac{k^n}{k!}$ is summable in `ℝ`. -/
theorem summable_pow_div_factorial_nat (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n / (k.factorial : ℝ)) := by
  have hterm : ∀ k : ℕ,
      (k : ℝ) ^ n / (k.factorial : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℝ) * (if j ≤ k then ((k - j).factorial : ℝ)⁻¹ else 0) := by
    intro k
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n)
    push_cast at hnat
    rw [hnat, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have hfac : (k.descFactorial j : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
        have hnat' : k.descFactorial j * (k - j).factorial = k.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial,
            Nat.choose_mul_factorial_mul_factorial hjk]
        exact_mod_cast hnat'
      have hkj0 : ((k - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
      simp only [hjk, ↓reduceIte]
      field_simp [hk0, hkj0]
      rw [mul_assoc, hfac]
    · have hdesc : k.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_not_ge hjk)
      simp [hjk, hdesc]
  simp_rw [hterm]
  exact summable_sum fun j _ ↦ (summable_indicator_inv_factorial j).mul_left _

/-- Dobiński's formula for Bell numbers: for every `n : ℕ`,
$B_n = e^{-1} \sum_{k=0}^{\infty} \frac{k^n}{k!}$. -/
theorem bell_eq_exp_inv_mul_tsum (n : ℕ) :
    (n.bell : ℝ) = (Real.exp 1)⁻¹ * ∑' k : ℕ, (k : ℝ) ^ n / (k.factorial : ℝ) := by
  have hf : Summable (fun k : ℕ ↦ ‖(k : ℝ) ^ n / (k.factorial : ℝ)‖) := by
    refine (summable_pow_div_factorial_nat n).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hg : Summable (fun i : ℕ ↦ ‖(-1 : ℝ) ^ i / (i.factorial : ℝ)‖) := by
    refine (Real.summable_pow_div_factorial 1).congr fun i ↦ ?_
    simp
  have hhas := hasSum_sum_range_mul_of_summable_norm hf hg
  have htend := hhas.tendsto_sum_nat
  have hpartial : ∀ ℓ : ℕ,
      ∑ m ∈ Finset.range (ℓ + 1),
          ∑ k ∈ Finset.range (m + 1),
            ((k : ℝ) ^ n / (k.factorial : ℝ)) *
              ((-1 : ℝ) ^ (m - k) / ((m - k).factorial : ℝ)) =
        ∑ k ∈ Finset.range (ℓ + 1),
          ((k : ℝ) ^ n / (k.factorial : ℝ)) *
            ∑ i ∈ Finset.range (ℓ - k + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) := by
    intro ℓ
    let F : ℕ → ℕ → ℝ := fun k i ↦
      ((k : ℝ) ^ n / (k.factorial : ℝ)) * ((-1 : ℝ) ^ i / (i.factorial : ℝ))
    have hswap :
        ∑ m ∈ Finset.range (ℓ + 1), ∑ k ∈ Finset.range (m + 1), F k (m - k) =
          ∑ k ∈ Finset.range (ℓ + 1), ∑ i ∈ Finset.range (ℓ + 1 - k), F k i :=
      Finset.sum_range_diag_flip (ℓ + 1) F
    refine hswap.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show ℓ + 1 - k = ℓ - k + 1 by omega, ← Finset.mul_sum]
  have hconst :
      (fun ℓ : ℕ ↦
          ∑ m ∈ Finset.range ℓ,
            ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) ^ n / (k.factorial : ℝ)) *
                ((-1 : ℝ) ^ (m - k) / ((m - k).factorial : ℝ))) =ᶠ[Filter.atTop]
        fun _ ↦ (n.bell : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨n + 1, fun ℓ hℓ ↦ ?_⟩
    rcases ℓ with _ | m
    · omega
    · dsimp only
      rw [hpartial m, ← bell_eq_sum_range_mul_altSum_of_le (n := n) (ℓ := m) (by omega)]
  have hlim :
      ((∑' k : ℕ, (k : ℝ) ^ n / (k.factorial : ℝ)) *
          ∑' i : ℕ, (-1 : ℝ) ^ i / (i.factorial : ℝ)) = (n.bell : ℝ) :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' hconst.symm)
  have hexp : ∑' i : ℕ, (-1 : ℝ) ^ i / (i.factorial : ℝ) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg 1, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, mul_comm] at hlim
  exact hlim.symm

/-- Concrete verification from `card_seqPattern_two`: $|\mathcal{T}_{3,2}| = 4$. -/
theorem card_seqPattern_three_two : Fintype.card (SeqPattern 3 2) = 4 := by
  rw [card_seqPattern_two (by decide)]
  decide

/-- Concrete verification from `card_seqPattern_self`: $|\mathcal{T}_{3,3}| = B_3 = 5$. -/
theorem card_seqPattern_three_three : Fintype.card (SeqPattern 3 3) = 5 := by
  rw [card_seqPattern_self 3, Nat.bell_eq_sum_stirlingSecond]
  decide

/-- Non-vacuity witness: on `Fin 3`, the transposition `Equiv.swap 0 1` deranges `2` symbols. -/
theorem exists_mem_permDerangeFinset_three_two :
    ∃ φ : Equiv.Perm (Fin 3), φ ∈ permDerangeFinset 3 2 := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  rw [mem_permDerangeFinset_iff]
  decide

end Papers.arxiv_2204_01808
