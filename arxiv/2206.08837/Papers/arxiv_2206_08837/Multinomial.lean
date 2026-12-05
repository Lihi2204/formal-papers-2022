module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2206_08837.Basic

/-!
# Moment Generating Stirling Numbers: Multinomial Representations

First part of Section 2.2 (*Advanced Topics*, lines 393--437) of Ludwig Frank,
*Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837`), establishing the
multinomial convolution and occupancy expansions for moment generating Stirling numbers of the
second kind $b_{i, j, k}$.

## Main declarations

- `momentStirlingSecond_sum_eq_sum_piAntidiag`,
  `momentStirlingSecond_sum_eq_sum_piAntidiag_filter`,
  `momentStirlingSecond_sum_fin_eq_sum_piAntidiag`,
  `momentStirlingSecond_sum_fin_eq_sum_piAntidiag_filter`.
- `nat_pow_eq_sum_piAntidiag_multinomial`,
  `momentStirlingSecond_sum_natCast_eq_sum_piAntidiag`,
  `momentStirlingSecond_eq_sum_multinomial_filter_pos`,
  `momentStirlingSecond_int_eq_sum_multinomial_filter_pos`,
  `momentStirlingSecond_zero_param_eq_sum_multinomial_filter_pos`,
  `stirlingSecond_mul_factorial_eq_sum_multinomial_filter_pos`,
  `sum_multinomial_filter_pos_ne_sum_multinomial_two`.

## Source correspondence

Source file: `main.tex`, Section 2.2 (lines 393--437):

- Theorem 2.18 (`\label{a36}`, lines 397--405) & Corollary 2.19 (`\label{a37}`,
  lines 416--437): `momentStirlingSecond_sum_eq_sum_piAntidiag`,
  `momentStirlingSecond_sum_eq_sum_piAntidiag_filter`,
  `momentStirlingSecond_sum_fin_eq_sum_piAntidiag`,
  `momentStirlingSecond_sum_fin_eq_sum_piAntidiag_filter`,
  `momentStirlingSecond_sum_natCast_eq_sum_piAntidiag`,
  `momentStirlingSecond_eq_sum_multinomial_filter_pos`,
  `momentStirlingSecond_int_eq_sum_multinomial_filter_pos`,
  `nat_pow_eq_sum_piAntidiag_multinomial`,
  `momentStirlingSecond_zero_param_eq_sum_multinomial_filter_pos`,
  `stirlingSecond_mul_factorial_eq_sum_multinomial_filter_pos`,
  `sum_multinomial_filter_pos_ne_sum_multinomial_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset
open Finset

/-! ### Multinomial convolution and occupancy representations -/

section Multinomial

variable {R : Type*} [CommRing R]

private lemma sum_piAntidiag_multinomial_prod_momentStirlingSecond {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (i : ℕ) (j : ι → ℕ) (k : ι → R) :
    momentStirlingSecond i (∑ r ∈ s, j r) (∑ r ∈ s, k r) =
      ∑ idx ∈ Finset.piAntidiag s i,
        (Nat.multinomial s idx : R) * ∏ r ∈ s, momentStirlingSecond (idx r) (j r) (k r) := by
  induction hs using Finset.Nonempty.cons_induction generalizing i with
  | singleton a =>
    have heq : Finset.piAntidiag ({a} : Finset ι) i = {Pi.single a i} := by
      ext f
      simp only [Finset.mem_piAntidiag, Finset.sum_singleton, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxa : x = a
        · subst hxa; simpa using h1
        · rw [Pi.single_eq_of_ne hxa]; exact Classical.not_not.mp (mt (h2 x) hxa)
      · subst h
        refine ⟨by simp, fun x hx ↦ ?_⟩
        by_contra hxa; simp [hxa] at hx
    rw [Finset.sum_singleton, Finset.sum_singleton, heq, Finset.sum_singleton,
      Finset.prod_singleton, Nat.multinomial_singleton, Nat.cast_one, one_mul, Pi.single_eq_same]
  | cons a s has hne ih =>
    rw [Finset.sum_cons, Finset.sum_cons, momentStirlingSecond_add_add, Finset.piAntidiag_cons,
      Finset.sum_disjiUnion]
    have hpair : ∀ p ∈ Finset.antidiagonal i,
        (∑ idx ∈ (Finset.piAntidiag s p.2).map
          (addRightEmbedding fun t ↦ if t = a then p.1 else 0),
          (Nat.multinomial (Finset.cons a s has) idx : R) *
            ∏ r ∈ Finset.cons a s has, momentStirlingSecond (idx r) (j r) (k r)) =
          (i.choose p.1 : R) * momentStirlingSecond p.1 (j a) (k a) *
            momentStirlingSecond p.2 (∑ r ∈ s, j r) (∑ r ∈ s, k r) := by
      intro p hp
      have hp_sum : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
      rw [Finset.sum_map, ih p.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rcases Finset.mem_piAntidiag.mp hg with ⟨hg_sum, hg_supp⟩
      have hga : g a = 0 := Classical.not_not.mp (mt (hg_supp a) has)
      let g' : ι → ℕ := addRightEmbedding (fun t ↦ if t = a then p.1 else 0) g
      have hg'a : g' a = p.1 := by simp [g', hga]
      have hg's : ∀ r ∈ s, g' r = g r := fun r hr ↦ by
        simp [g', ne_of_mem_of_not_mem hr has]
      have hsum_s : ∑ r ∈ s, g' r = p.2 :=
        (Finset.sum_congr rfl fun r hr ↦ hg's r hr).trans hg_sum
      have hmult : Nat.multinomial (Finset.cons a s has) g' =
          i.choose p.1 * Nat.multinomial s g := by
        rw [Nat.multinomial_cons, hg'a, hsum_s, hp_sum,
          Nat.multinomial_congr fun r hr ↦ hg's r hr]
      have hprod : (∏ r ∈ Finset.cons a s has, momentStirlingSecond (g' r) (j r) (k r)) =
          momentStirlingSecond p.1 (j a) (k a) *
            ∏ r ∈ s, momentStirlingSecond (g r) (j r) (k r) := by
        rw [Finset.prod_cons, hg'a]
        exact congrArg (momentStirlingSecond p.1 (j a) (k a) * ·)
          (Finset.prod_congr rfl fun r hr ↦ by rw [hg's r hr])
      change (Nat.multinomial (Finset.cons a s has) g' : R) *
          (∏ r ∈ Finset.cons a s has, momentStirlingSecond (g' r) (j r) (k r)) = _
      rw [hmult, hprod, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hpair,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun m n ↦ (i.choose m : R) * momentStirlingSecond m (j a) (k a) *
          momentStirlingSecond n (∑ r ∈ s, j r) (∑ r ∈ s, k r))]

/-- Multinomial convolution representation of moment generating Stirling numbers of the second kind
over a nonempty finite index type $\iota$:
$b_{i, \sum_r j_r, \sum_r k_r} = \sum_{\sum_r i_r = i} \binom{i}{i_1, \dots, i_l} \prod_r
b_{i_r, j_r, k_r}$. -/
theorem momentStirlingSecond_sum_eq_sum_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (i : ℕ) (j : ι → ℕ) (k : ι → R) :
    momentStirlingSecond i (∑ r, j r) (∑ r, k r) =
      ∑ idx ∈ Finset.piAntidiag Finset.univ i,
        (Nat.multinomial Finset.univ idx : R) * ∏ r, momentStirlingSecond (idx r) (j r) (k r) :=
  sum_piAntidiag_multinomial_prod_momentStirlingSecond Finset.univ_nonempty i j k

/-- Restricted-support multinomial convolution over a nonempty finite index type $\iota$, summing
only over tuples satisfying $j_r \le i_r$ for every $r$. -/
theorem momentStirlingSecond_sum_eq_sum_piAntidiag_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (i : ℕ) (j : ι → ℕ) (k : ι → R) :
    momentStirlingSecond i (∑ r, j r) (∑ r, k r) =
      ∑ idx ∈ (Finset.piAntidiag Finset.univ i).filter (fun idx ↦ ∀ r, j r ≤ idx r),
        (Nat.multinomial Finset.univ idx : R) * ∏ r, momentStirlingSecond (idx r) (j r) (k r) := by
  rw [momentStirlingSecond_sum_eq_sum_piAntidiag]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun idx hmem hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; push Not at hnot
  obtain ⟨r, hr⟩ := hnot hmem
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (momentStirlingSecond_eq_zero_of_lt hr (k r)),
    mul_zero]

/-- `Fin l`-indexed multinomial convolution for $l \ge 1$ (Eq. `\label{a36}`):
$b_{i, \sum_{r=1}^l j_r, \sum_{r=1}^l k_r} = \sum_{i_1 + \dots + i_l = i}
\binom{i}{i_1, \dots, i_l} \prod_{r=1}^l b_{i_r, j_r, k_r}$. -/
theorem momentStirlingSecond_sum_fin_eq_sum_piAntidiag (i : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (j : Fin l → ℕ) (k : Fin l → R) :
    momentStirlingSecond i (∑ r, j r) (∑ r, k r) = ∑ idx ∈ Finset.piAntidiag Finset.univ i,
      (Nat.multinomial Finset.univ idx : R) * ∏ r, momentStirlingSecond (idx r) (j r) (k r) := by
  have _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact momentStirlingSecond_sum_eq_sum_piAntidiag i j k

/-- `Fin l`-indexed restricted-domain multinomial convolution for $l \ge 1$, summing over tuples
with $j_r \le i_r$ for all $r : \mathrm{Fin}\, l$ (line 404). -/
theorem momentStirlingSecond_sum_fin_eq_sum_piAntidiag_filter (i : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (j : Fin l → ℕ) (k : Fin l → R) :
    momentStirlingSecond i (∑ r, j r) (∑ r, k r) =
      ∑ idx ∈ (Finset.piAntidiag Finset.univ i).filter (fun idx ↦ ∀ r, j r ≤ idx r),
        (Nat.multinomial Finset.univ idx : R) * ∏ r, momentStirlingSecond (idx r) (j r) (k r) := by
  rw [momentStirlingSecond_sum_fin_eq_sum_piAntidiag i hl j k]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun idx hmem hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; push Not at hnot; obtain ⟨r, hr⟩ := hnot hmem
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (momentStirlingSecond_eq_zero_of_lt hr (k r)),
    mul_zero]

/-- Multinomial power expansion $j^i = \sum_{i_1 + \dots + i_j = i} \binom{i}{i_1, \dots, i_j}$
over any commutative ring $R$ (line 434). -/
theorem nat_pow_eq_sum_piAntidiag_multinomial (i j : ℕ) :
    (j : R) ^ i =
      ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin j)) i,
        (Nat.multinomial (Finset.univ : Finset (Fin j)) idx : R) := by
  simpa using Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin j)) (fun _ ↦ (1 : R)) i

/-- Eq. `\label{a37}`: for $i, k \in \mathbb{N}$, $l \ge 1$, and
$j : \mathrm{Fin}\, l \to \mathbb{N}$,
$b_{i, \sum_{r=1}^l j_r, k} = \sum_{i_1 + \dots + i_{l + k} = i}
\binom{i}{i_1, \dots, i_{l + k}} \prod_{r=1}^l b_{i_r, j_r, 0}$. -/
theorem momentStirlingSecond_sum_natCast_eq_sum_piAntidiag (i : ℕ) {l : ℕ} (hl : 1 ≤ l) (k : ℕ)
    (j : Fin l → ℕ) :
    momentStirlingSecond i (∑ r, j r) (k : R) =
      ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (l + k))) i,
        (Nat.multinomial (Finset.univ : Finset (Fin (l + k))) idx : R) *
          ∏ r : Fin l, momentStirlingSecond (idx (Fin.castAdd k r)) (j r) (0 : R) := by
  let jExt : Fin (l + k) → ℕ := Fin.append j (fun _ ↦ 0)
  let kExt : Fin (l + k) → R := Fin.append (fun _ ↦ (0 : R)) (fun _ ↦ (1 : R))
  have hj_sum : ∑ x : Fin (l + k), jExt x = ∑ r : Fin l, j r := by
    rw [← finSumFinEquiv.sum_comp]; simp [jExt, Fintype.sum_sum_type]
  have hk_sum : ∑ x : Fin (l + k), kExt x = (k : R) := by
    rw [← finSumFinEquiv.sum_comp]; simp [kExt, Fintype.sum_sum_type]
  rw [← hj_sum, ← hk_sum,
    momentStirlingSecond_sum_fin_eq_sum_piAntidiag i (by omega : 1 ≤ l + k) jExt kExt]
  refine Finset.sum_congr rfl fun idx _ ↦ congrArg ((Nat.multinomial Finset.univ idx : R) * ·) ?_
  rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  have hright : ∏ x : Fin k,
      momentStirlingSecond (idx (finSumFinEquiv (Sum.inr x)))
        (jExt (finSumFinEquiv (Sum.inr x))) (kExt (finSumFinEquiv (Sum.inr x))) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by simp [jExt, kExt, finSumFinEquiv_apply_right, Fin.append_right]
  rw [hright, mul_one]
  exact Finset.prod_congr rfl fun r _ ↦ by
    simp [jExt, kExt, finSumFinEquiv_apply_left, Fin.append_left]

/-- Eq. `\label{a38}` over any commutative ring $R$: for all $i, j, k \in \mathbb{N}$,
$b_{i, j, k} = \sum_{i_1 + \dots + i_{j + k} = i,\, i_1 > 0, \dots, i_j > 0}
\binom{i}{i_1, \dots, i_{j + k}}$. -/
theorem momentStirlingSecond_eq_sum_multinomial_filter_pos (i j k : ℕ) :
    momentStirlingSecond i j (k : R) =
      ∑ idx ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (j + k))) i).filter
          (fun idx ↦ ∀ r : Fin j, 0 < idx (Fin.castAdd k r)),
        (Nat.multinomial (Finset.univ : Finset (Fin (j + k))) idx : R) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [momentStirlingSecond_zero_right, nat_pow_eq_sum_piAntidiag_multinomial]
    let e : Fin k ≃ Fin (0 + k) := finCongr (Nat.zero_add k).symm
    refine Finset.sum_nbij' (fun idx x ↦ idx (e.symm x)) (fun idx x ↦ idx (e x)) ?_ ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun r ↦ Fin.elim0 r⟩
      rw [← e.sum_comp]; exact (Finset.mem_piAntidiag.mp hidx).1
    · intro idx hidx
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [← e.symm.sum_comp]
      simpa using (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hidx).1).1
    · intro idx _; funext x; simp
    · intro idx _; funext x; simp
    · intro idx _
      congr 1
      rw [Nat.multinomial, Nat.multinomial, ← e.sum_comp, ← e.prod_comp]
      simp
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have h37 := momentStirlingSecond_sum_natCast_eq_sum_piAntidiag (R := R) i hj1 k (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h37
    rw [h37, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases hpos : ∀ r : Fin j, 0 < idx (Fin.castAdd k r)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
      have hprod : (∏ r : Fin j, momentStirlingSecond (idx (Fin.castAdd k r)) 1 (0 : R)) = 1 :=
        Finset.prod_eq_one fun r _ ↦ by
          rw [momentStirlingSecond_one_right, zero_add, one_pow, zero_pow (hpos r).ne', sub_zero]
      rw [hprod, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
      push Not at hpos; obtain ⟨r, hr⟩ := hpos
      have hzero : momentStirlingSecond (idx (Fin.castAdd k r)) 1 (0 : R) = 0 := by
        rw [Nat.le_zero.mp hr]; exact momentStirlingSecond_zero_succ 0 (0 : R)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero, mul_zero]

/-- Integer specialization of Eq. `\label{a38}`. -/
theorem momentStirlingSecond_int_eq_sum_multinomial_filter_pos (i j k : ℕ) :
    momentStirlingSecond i j (k : ℤ) =
      ((∑ idx ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (j + k))) i).filter
          (fun idx ↦ ∀ r : Fin j, 0 < idx (Fin.castAdd k r)),
        Nat.multinomial (Finset.univ : Finset (Fin (j + k))) idx : ℕ) : ℤ) := by
  rw [momentStirlingSecond_eq_sum_multinomial_filter_pos, Nat.cast_sum]

/-- Specialization of Eq. `\label{a38}` to $k = 0$ (line 436):
$b_{i, j, 0} = \sum_{i_1 + \dots + i_j = i,\, i_1 > 0, \dots, i_j > 0}
\binom{i}{i_1, \dots, i_j}$. -/
theorem momentStirlingSecond_zero_param_eq_sum_multinomial_filter_pos (i j : ℕ) :
    momentStirlingSecond i j (0 : R) =
      ∑ idx ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin j)) i).filter
          (fun idx ↦ ∀ r : Fin j, 0 < idx r),
        (Nat.multinomial (Finset.univ : Finset (Fin j)) idx : R) := by
  simpa using momentStirlingSecond_eq_sum_multinomial_filter_pos (R := R) i j 0

/-- Natural-number identity $S(i, j)\, j! =
\sum_{i_1 + \dots + i_j = i,\, i_1 > 0, \dots, i_j > 0} \binom{i}{i_1, \dots, i_j}$ noted on
line 437. -/
theorem stirlingSecond_mul_factorial_eq_sum_multinomial_filter_pos (i j : ℕ) :
    Nat.stirlingSecond i j * j.factorial =
      ∑ idx ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin j)) i).filter
          (fun idx ↦ ∀ r : Fin j, 0 < idx r),
        Nat.multinomial (Finset.univ : Finset (Fin j)) idx := by
  have h := momentStirlingSecond_zero_param_eq_sum_multinomial_filter_pos (R := ℤ) i j
  rw [momentStirlingSecond_zero_param, ← Nat.cast_sum] at h
  exact_mod_cast h

/-- Concrete witness at $(i, j) = (2, 2)$ that the positive-restricted multinomial sum ($2$) and
the unrestricted multinomial sum ($2^2 = 4$) are distinct (line 437). -/
theorem sum_multinomial_filter_pos_ne_sum_multinomial_two :
    (∑ idx ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2).filter
        (fun idx ↦ ∀ r : Fin 2, 0 < idx r),
      Nat.multinomial (Finset.univ : Finset (Fin 2)) idx) ≠
    ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
      Nat.multinomial (Finset.univ : Finset (Fin 2)) idx := by
  rw [← stirlingSecond_mul_factorial_eq_sum_multinomial_filter_pos 2 2]
  have hunr := nat_pow_eq_sum_piAntidiag_multinomial (R := ℤ) 2 2
  rw [← Nat.cast_sum] at hunr
  have hunr_nat : (∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
      Nat.multinomial (Finset.univ : Finset (Fin 2)) idx) = 4 := by exact_mod_cast hunr.symm
  rw [hunr_nat, Nat.stirlingSecond_self]
  decide

end Multinomial

end Papers.arxiv_2206_08837
