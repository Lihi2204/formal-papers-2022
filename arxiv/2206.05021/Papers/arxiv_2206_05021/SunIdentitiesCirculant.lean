module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Generalization and Alternative
   Proof of Two Identities Posed by Sun", arXiv:2206.05021 (v3),
   https://arxiv.org/abs/2206.05021v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_05021.CirculantMinors
public import Papers.arxiv_2206_05021.RootSums
public import Papers.arxiv_2206_05021.TrigCirculantFamilies

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Derivations of Sun's Two Derangement Identities

This module specializes `Papers.arxiv_2206_05021.TrigCirculantFamilies` and
`Papers.arxiv_2206_05021.CirculantMinors` to Theorems `\label{thm:1}` and `\label{thm:2}`
of Keqin Liu's note (`arXiv:2206.05021v3`, `main.tex` lines 172–186).

## Main declarations

- `Papers.arxiv_2206_05021.circulantFnEigenvalue_one_sub`,
  `Papers.arxiv_2206_05021.circulantFnEigenvalue_one_sub_zero_at_neg_half`,
  `Papers.arxiv_2206_05021.range_circulantFnEigenvalue_one_sub`,
  `Papers.arxiv_2206_05021.circulantFnEigenvalue_cayley`, and
  `Papers.arxiv_2206_05021.range_circulantFnEigenvalue_cayley`: specializations for
  $(a, b, c) = (1, 0, 0)$ and $(1, 1, 1)$, Condition (ii) vanishing, and eigenvalue ranges.
- `Papers.arxiv_2206_05021.sun_identity_one_via_circulant` and
  `Papers.arxiv_2206_05021.sun_identity_two_via_circulant`: Sun's two derangement identities
  (`\label{thm:1}` and `\label{thm:2}`, `\eqref{eqn:odd1}` and `\eqref{eqn:odd2}`).

## Source correspondence

- `main.tex` Section 2 (`lines 172–186`) and Section 1 Theorems `\label{thm:1}`–`\label{thm:2}`
  (`\eqref{eqn:odd1}`, `\eqref{eqn:odd2}`, `arXiv:2206.05021v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05021

section SunIdentitiesCirculant

private lemma circulantFnEigenvalue_eq_sum (n : ℕ) (f : ℤ → ℂ) (ζ : ℂ) (i : ℤ) :
    circulantFnEigenvalue n f ζ i = ∑ k : Fin n, f (k : ℤ) * ζ ^ (-((k : ℤ) * i)) :=
  rfl

/-- Closed-form Fourier eigenvalues of the Identity-1 specialization $(a, b, c) = (1, 0, 0)$
(`main.tex` lines 172–179): $\lambda_0 = m / 2$ and $\lambda_i = m / 2 - i$ for $1 \le i \le m$. -/
theorem circulantFnEigenvalue_one_sub {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (i : Fin (m + 1)) :
    circulantFnEigenvalue (m + 1) (generalTrigCirculantFn (m + 1) ζ 1 0 0) ζ (i : ℤ) =
      if (i : ℕ) = 0 then ((m : ℂ) / 2) else ((m : ℂ) / 2 - ((i : ℕ) : ℂ)) := by
  let f := generalTrigCirculantFn (m + 1) ζ 1 0 0
  have hf_sum : circulantFnEigenvalue (m + 1) f ζ (i : ℤ) =
      ∑ k ∈ Finset.Ico 1 (m + 1),
        ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ))) / (1 - ζ ^ k) := by
    rw [circulantFnEigenvalue_eq_sum]
    dsimp only [f]
    simp only [generalTrigCirculantFn_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (if ((m + 1 : ℕ) : ℤ) ∣ (k : ℤ) then 0
          else (1 + 0 * ζ ^ (0 * (k : ℤ))) / (1 - ζ ^ (k : ℤ))) *
            ζ ^ (-((k : ℤ) * (i : ℤ)))) (m + 1),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, dvd_zero, ↓reduceIte, zero_mul]
    rw [zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have hndvd : ¬ (((m + 1 : ℕ) : ℤ) ∣ (k : ℤ)) := by
      intro hd
      exact absurd (Nat.le_of_dvd hk.1 (Int.ofNat_dvd.mp hd)) (by omega)
    simp only [hndvd, ↓reduceIte, add_zero, zpow_natCast, div_mul_eq_mul_div, one_mul, ← mul_neg]
  rw [hf_sum]
  split_ifs with hi0
  · rw [hi0]
    simp only [Nat.cast_zero, neg_zero, mul_zero, zpow_zero, one_div]
    rw [sum_inv_one_sub_pow (by omega) hζ]
    push_cast; ring
  · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hrew : ∑ k ∈ Finset.Ico 1 (m + 1),
        ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ))) / (1 - ζ ^ k) =
        ∑ k ∈ Finset.Ico 1 (m + 1), ζ ^ (k * (m + 1 - (i : ℕ))) / (1 - ζ ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [← zpow_natCast]
      refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨(k : ℤ), ?_⟩
      have hsub : ((m + 1 - (i : ℕ) : ℕ) : ℤ) = (m : ℤ) + 1 - (i : ℤ) := by omega
      push_cast; rw [hsub]; ring
    rw [hrew, sum_pow_div_one_sub_pow (by omega) hζ (by omega) (by omega)]
    have hsub : ((m + 1 - (i : ℕ) : ℕ) : ℂ) = (m : ℂ) + 1 - ((i : ℕ) : ℂ) := by
      have : (i : ℕ) ≤ m + 1 := by omega
      push_cast [Nat.cast_sub this]; ring
    rw [hsub]
    push_cast; ring

/-- Closed-form Fourier eigenvalues of the Cayley specialization $(a, b, c) = (1, 1, 1)$
(`main.tex` lines 180–186): $\lambda_0 = 0$ and $\lambda_i = (m + 1) - 2i$ for $1 \le i \le m$. -/
theorem circulantFnEigenvalue_cayley {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (i : Fin (m + 1)) :
    circulantFnEigenvalue (m + 1) (generalTrigCirculantFn (m + 1) ζ 1 1 1) ζ (i : ℤ) =
      if (i : ℕ) = 0 then 0 else (((m + 1 : ℕ) : ℂ) - 2 * ((i : ℕ) : ℂ)) := by
  let f := generalTrigCirculantFn (m + 1) ζ 1 1 1
  have hf_sum : circulantFnEigenvalue (m + 1) f ζ (i : ℤ) =
      ∑ k ∈ Finset.Ico 1 (m + 1),
        (2 * (ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ))) / (1 - ζ ^ k)) -
          ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ)))) := by
    rw [circulantFnEigenvalue_eq_sum]
    dsimp only [f]
    simp only [generalTrigCirculantFn_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (if ((m + 1 : ℕ) : ℤ) ∣ (k : ℤ) then 0
          else (1 + 1 * ζ ^ (1 * (k : ℤ))) / (1 - ζ ^ (k : ℤ))) *
            ζ ^ (-((k : ℤ) * (i : ℤ)))) (m + 1),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, dvd_zero, ↓reduceIte, zero_mul]
    rw [zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have hndvd : ¬ (((m + 1 : ℕ) : ℤ) ∣ (k : ℤ)) := by
      intro hd
      exact absurd (Nat.le_of_dvd hk.1 (Int.ofNat_dvd.mp hd)) (by omega)
    have hden : 1 - ζ ^ k ≠ 0 := one_sub_pow_ne_zero hζ hk.1 hk.2
    simp only [hndvd, ↓reduceIte, one_mul, zpow_natCast, ← mul_neg]
    field_simp [hden]
    ring
  rw [hf_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  split_ifs with hi0
  · rw [hi0]
    simp only [Nat.cast_zero, neg_zero, mul_zero, zpow_zero, one_div]
    rw [sum_inv_one_sub_pow (by omega) hζ, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast; ring
  · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hrew1 : ∑ k ∈ Finset.Ico 1 (m + 1),
        ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ))) / (1 - ζ ^ k) =
        ∑ k ∈ Finset.Ico 1 (m + 1), ζ ^ (k * (m + 1 - (i : ℕ))) / (1 - ζ ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [← zpow_natCast]
      refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨(k : ℤ), ?_⟩
      have hsub : ((m + 1 - (i : ℕ) : ℕ) : ℤ) = (m : ℤ) + 1 - (i : ℤ) := by omega
      push_cast; rw [hsub]; ring
    have hrew2 : ∑ k ∈ Finset.Ico 1 (m + 1), ζ ^ ((k : ℤ) * (-((i : ℕ) : ℤ))) =
        ∑ k ∈ Finset.Ico 1 (m + 1), (ζ ^ (m + 1 - (i : ℕ))) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← zpow_natCast]
      refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨(k : ℤ), ?_⟩
      have hsub : ((m + 1 - (i : ℕ) : ℕ) : ℤ) = (m : ℤ) + 1 - (i : ℤ) := by omega
      push_cast; rw [hsub]; ring
    have hgeom : ∑ k ∈ Finset.Ico 1 (m + 1), (ζ ^ (m + 1 - (i : ℕ))) ^ k = -1 := by
      have hne1 : ζ ^ (m + 1 - (i : ℕ)) ≠ 1 :=
        hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have h0 : ∑ k ∈ Finset.range (m + 1), (ζ ^ (m + 1 - (i : ℕ))) ^ k = 0 := by
        rw [geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
          zero_div]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero] at h0
      linear_combination h0
    rw [hrew1, hrew2, sum_pow_div_one_sub_pow (by omega) hζ (by omega) (by omega), hgeom]
    have hsub : ((m + 1 - (i : ℕ) : ℕ) : ℂ) = (m : ℂ) + 1 - ((i : ℕ) : ℂ) := by
      have : (i : ℕ) ≤ m + 1 := by omega
      push_cast [Nat.cast_sub this]; ring
    rw [hsub]
    push_cast; ring

/-- Condition (ii) for the Identity-1 specialization (`main.tex` line 179): for odd $n > 1$
and primitive $n$-th root $\zeta$, $\lambda_{-(n + 1)/2} = \sum_{k=0}^{n-1} f(k) \zeta^{k(n+1)/2}
= 0$. -/
theorem circulantFnEigenvalue_one_sub_zero_at_neg_half {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    circulantFnEigenvalue n (generalTrigCirculantFn n ζ 1 0 0) ζ (-(((n : ℤ) + 1) / 2)) = 0 := by
  obtain ⟨k, rfl⟩ := hodd
  have hm_pos : 0 < 2 * k := by omega
  let s : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hmod :
      (-((((2 * k + 1 : ℕ) : ℤ) + 1) / 2)) ≡ (s : ℤ) [ZMOD ((2 * k + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨1, ?_⟩
    have hdiv : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = (k : ℤ) + 1 := by omega
    rw [hdiv]
    dsimp only [s]
    push_cast; ring
  rw [circulantFnEigenvalue_modEq (by omega) hζ _ hmod, circulantFnEigenvalue_one_sub hm_pos hζ s]
  have hs0 : (s : ℕ) ≠ 0 := by dsimp only [s]; omega
  simp only [hs0, ↓reduceIte, s]
  push_cast; ring

/-- Complete eigenvalue set for the Identity-1 specialization (`main.tex` line 179): for odd
$n > 1$, the eigenvalues are $\{-\frac{n - 1}{2}, \ldots, -1, 0, 1, \ldots, \frac{n - 1}{2}\}$. -/
theorem range_circulantFnEigenvalue_one_sub {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Set.range (fun i : Fin n ↦
        circulantFnEigenvalue n (generalTrigCirculantFn n ζ 1 0 0) ζ (i : ℤ)) =
      (fun t : ℤ ↦ (t : ℂ)) '' Set.Icc (-(((n : ℤ) - 1) / 2)) (((n : ℤ) - 1) / 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk0 : 0 < k := by omega
  have hm_pos : 0 < 2 * k := by omega
  have hdiv : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) := by omega
  rw [hdiv]
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    rw [circulantFnEigenvalue_one_sub hm_pos hζ i]
    split_ifs with hi0
    · refine ⟨(k : ℤ), ⟨by omega, by omega⟩, ?_⟩
      push_cast; ring
    · refine ⟨(k : ℤ) - ((i : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_⟩
      push_cast; ring
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases htk : t = (k : ℤ)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [circulantFnEigenvalue_one_sub hm_pos hζ]
      simp [htk]
    · have hi_lt : ((k : ℤ) - t).toNat < 2 * k + 1 := by omega
      have hi_ne : ((k : ℤ) - t).toNat ≠ 0 := by omega
      refine ⟨⟨((k : ℤ) - t).toNat, hi_lt⟩, ?_⟩
      rw [circulantFnEigenvalue_one_sub hm_pos hζ]
      simp only [hi_ne, ↓reduceIte]
      have hcast : ((((k : ℤ) - t).toNat : ℕ) : ℤ) = (k : ℤ) - t :=
        Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast (((k : ℤ) - t).toNat), hcast]
      push_cast; ring

/-- Complete eigenvalue set for the Cayley specialization (`main.tex` line 186): for odd $n > 1$,
the eigenvalues are $\{-(n - 2), -(n - 4), \ldots, -1, 0, 1, \ldots, n - 4, n - 2\}$. -/
theorem range_circulantFnEigenvalue_cayley {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Set.range (fun i : Fin n ↦
        circulantFnEigenvalue n (generalTrigCirculantFn n ζ 1 1 1) ζ (i : ℤ)) =
      (fun t : ℤ ↦ (t : ℂ)) ''
        {t : ℤ | -((n : ℤ) - 2) ≤ t ∧ t ≤ (n : ℤ) - 2 ∧ (t = 0 ∨ Odd t)} := by
  obtain ⟨k, rfl⟩ := hodd
  have hk0 : 0 < k := by omega
  have hm_pos : 0 < 2 * k := by omega
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    rw [circulantFnEigenvalue_cayley hm_pos hζ i]
    split_ifs with hi0
    · refine ⟨0, ⟨by omega, by omega, Or.inl rfl⟩, by simp⟩
    · refine ⟨((2 * k + 1 : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ),
        ⟨by omega, by omega, Or.inr ⟨(k : ℤ) - ((i : ℕ) : ℤ), by push_cast; ring⟩⟩, ?_⟩
      push_cast; ring
  · rintro ⟨t, ⟨ht1, ht2, ht3⟩, rfl⟩
    rcases ht3 with rfl | ⟨r, rfl⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [circulantFnEigenvalue_cayley hm_pos hζ]
      simp
    · have hi_lt : ((k : ℤ) - r).toNat < 2 * k + 1 := by omega
      have hi_ne : ((k : ℤ) - r).toNat ≠ 0 := by omega
      refine ⟨⟨((k : ℤ) - r).toNat, hi_lt⟩, ?_⟩
      rw [circulantFnEigenvalue_cayley hm_pos hζ]
      simp only [hi_ne, ↓reduceIte]
      have hcast : ((((k : ℤ) - r).toNat : ℕ) : ℤ) = (k : ℤ) - r :=
        Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast (((k : ℤ) - r).toNat), hcast]
      push_cast; ring

/-- Theorem `\label{thm:1}` (`\eqref{eqn:odd1}`, Trigonometric Identity-1), proved from
Theorem `\label{thm:det}` (`det_principalMinor_circulant`): for odd $n > 1$ and primitive $n$-th
root of unity $\zeta \in \mathbb{C}$,
$$\sum_{\tau \in D(n-1)} \mathrm{sign}(\tau) \prod_{j=1}^{n-1} \frac{1}{1 - \zeta^{j - \tau(j)}} =
\frac{(-1)^{(n-1)/2}}{n} \left(\left(\frac{n-1}{2}\right)!\right)^2.$$ -/
theorem sun_identity_one_via_circulant {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements (Fin (n - 1)),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin (n - 1), (1 - ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ)))⁻¹ =
      (-1 : ℂ) ^ ((n - 1) / 2) / (n : ℂ) * (((((n - 1) / 2).factorial : ℂ)) ^ 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk0 : 0 < k := by omega
  have hm_eq : 2 * k + 1 - 1 = 2 * k := by omega
  have hk_eq : (2 * k) / 2 = k := by omega
  rw [hm_eq, hk_eq]
  generalize hm_def : 2 * k = m
  have hm_pos : 0 < m := by omega
  have hm_even : m = 2 * k := hm_def.symm
  have hζ' : IsPrimitiveRoot ζ (m + 1) := hm_def ▸ hζ
  let f := generalTrigCirculantFn (m + 1) ζ 1 0 0
  have hf_per : IsZPeriodic (m + 1) f := isZPeriodic_generalTrigCirculantFn (by omega) hζ' 1 0 0
  have hf0 : f 0 = 0 := by simp [f, generalTrigCirculantFn_apply]
  let s : Fin (m + 1) := ⟨k, by omega⟩
  have hzero : circulantFnEigenvalue (m + 1) f ζ (s : ℤ) = 0 := by
    rw [circulantFnEigenvalue_one_sub hm_pos hζ']
    simp only [s, show k ≠ 0 by omega, ↓reduceIte, hm_even]
    push_cast; ring
  have hdet := det_principalMinor_circulant hζ' hf_per hzero (Fin.last m)
  rw [det_circulantFromFn_last_minor_eq_derangements hf0] at hdet
  have hLHS : ∑ τ : derangements (Fin m),
      (Equiv.Perm.sign τ.1 : ℂ) * ∏ j : Fin m, f (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ)) =
      ∑ τ : derangements (Fin m),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin m, (1 - ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ)))⁻¹ := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hndvd := not_dvd_succ_sub_of_ne (m := m) (Ne.symm (τ.2 j))
    simp only [f, generalTrigCirculantFn_apply, hndvd, ↓reduceIte, zero_mul, add_zero, one_div]
  rw [hLHS] at hdet
  have hprod_eval : (∏ i : Fin m,
      circulantFnEigenvalue (m + 1) f ζ ((s.succAbove i : Fin (m + 1)) : ℤ)) =
      (-1 : ℂ) ^ k * (((k.factorial : ℂ)) ^ 2) := by
    let g : ℕ → ℂ := fun i ↦
      if i = 0 then (k : ℂ) else if i < k then ((k : ℂ) - (i : ℂ)) else -((i + 1 - k : ℕ) : ℂ)
    have hterm : ∀ i : Fin m,
        circulantFnEigenvalue (m + 1) f ζ ((s.succAbove i : Fin (m + 1)) : ℤ) =
          g (i : ℕ) := by
      intro i
      rw [circulantFnEigenvalue_one_sub hm_pos hζ']
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
        subst hi_eq
        rw [Fin.succAbove_of_castSucc_lt s ⟨0, hm_pos⟩ (Fin.lt_def.mpr hk0)]
        simp [g, hm_even]
      · by_cases hik : (i : ℕ) < k
        · have hs_lt : ((s.succAbove i : Fin (m + 1)) : ℕ) = (i : ℕ) := by
            simp [Fin.succAbove, Fin.lt_def, s, hik]
          simp only [g, hi0, hik, ↓reduceIte, hs_lt, hm_even]
          push_cast; ring
        · have hs_ge : ((s.succAbove i : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := by
            simp [Fin.succAbove, Fin.lt_def, s, hik]
          simp only [g, hi0, hik, ↓reduceIte, hs_ge, hm_even]
          have hsub : (((i : ℕ) + 1 - k : ℕ) : ℂ) = ((i : ℕ) : ℂ) + 1 - (k : ℂ) := by
            have : k ≤ (i : ℕ) + 1 := by omega
            push_cast [Nat.cast_sub this]; ring
          rw [hsub]
          push_cast; ring
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Fin.prod_univ_eq_prod_range g, hm_even]
    have hIco : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
      ext x; simp; omega
    rw [hIco, Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp at hx1 hx2; omega)]
    have hp1 : ∏ i ∈ Finset.range k, g i = (k.factorial : ℂ) := by
      have hrew : ∀ i ∈ Finset.range k, g i = ((k - i : ℕ) : ℂ) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        have hsub : ((k - i : ℕ) : ℂ) = (k : ℂ) - (i : ℂ) := by
          push_cast [Nat.cast_sub (le_of_lt hi)]; ring
        simp only [g, hi, ↓reduceIte]
        split_ifs with h0
        · subst h0; simp
        · exact hsub.symm
      rw [Finset.prod_congr rfl hrew]
      have hbij : ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℂ) =
          ∏ r ∈ Finset.range k, ((r + 1 : ℕ) : ℂ) := by
        refine Finset.prod_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
        · intro r hr; simp at hr; exact ⟨k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; simp at hi; congr 1; omega
      rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    have hp2 : ∏ i ∈ Finset.Ico k (2 * k), g i = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
      have hrew : ∀ i ∈ Finset.Ico k (2 * k), g i = (-1 : ℂ) * ((i + 1 - k : ℕ) : ℂ) := by
        intro i hi
        simp only [Finset.mem_Ico] at hi
        simp only [g, show i ≠ 0 by omega, show ¬ i < k by omega, ↓reduceIte, neg_one_mul]
      rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
        show 2 * k - k = k by omega]
      congr 1
      have hbij : ∏ i ∈ Finset.Ico k (2 * k), ((i + 1 - k : ℕ) : ℂ) =
          ∏ r ∈ Finset.range k, ((r + 1 : ℕ) : ℂ) := by
        refine Finset.prod_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
        · intro i hi; simp at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
        · intro r hr; simp at hr; exact ⟨r + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp at hi; congr 1; omega
      rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    rw [hp1, hp2]
    ring
  rw [hdet, hprod_eval, hm_even]
  push_cast
  ring

/-- Theorem `\label{thm:2}` (`\eqref{eqn:odd2}`, Trigonometric Identity-2), proved from
Theorem `\label{thm:det}` (`det_principalMinor_circulant`): for odd $n > 1$ and primitive $n$-th
root of unity $\zeta \in \mathbb{C}$,
$$\sum_{\tau \in D(n-1)} \mathrm{sign}(\tau)
\prod_{j=1}^{n-1} \frac{1 + \zeta^{j - \tau(j)}}{1 - \zeta^{j - \tau(j)}} =
(-1)^{(n-1)/2} \frac{((n-2)!!)^2}{n}.$$ -/
theorem sun_identity_two_via_circulant {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements (Fin (n - 1)),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin (n - 1),
            (1 + ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ))) /
              (1 - ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ))) =
      (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 2).doubleFactorial : ℂ)) ^ 2 / (n : ℂ)) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk0 : 0 < k := by omega
  have hm_eq : 2 * k + 1 - 1 = 2 * k := by omega
  have hk_eq : (2 * k) / 2 = k := by omega
  have h2k_eq : 2 * k + 1 - 2 = 2 * k - 1 := by omega
  rw [hm_eq, hk_eq, h2k_eq]
  generalize hm_def : 2 * k = m
  have hm_pos : 0 < m := by omega
  have hm_even : m = 2 * k := hm_def.symm
  have hζ' : IsPrimitiveRoot ζ (m + 1) := hm_def ▸ hζ
  let f := generalTrigCirculantFn (m + 1) ζ 1 1 1
  have hf_per : IsZPeriodic (m + 1) f := isZPeriodic_generalTrigCirculantFn (by omega) hζ' 1 1 1
  have hf0 : f 0 = 0 := by simp [f, generalTrigCirculantFn_apply]
  have hzero : circulantFnEigenvalue (m + 1) f ζ (0 : ℤ) = 0 := by
    have h0 := circulantFnEigenvalue_cayley hm_pos hζ' (0 : Fin (m + 1))
    simpa using h0
  have hdet := det_principalMinor_circulant hζ' hf_per (s := (0 : Fin (m + 1))) hzero (Fin.last m)
  rw [det_circulantFromFn_last_minor_eq_derangements hf0] at hdet
  have hLHS : ∑ τ : derangements (Fin m),
      (Equiv.Perm.sign τ.1 : ℂ) * ∏ j : Fin m, f (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ)) =
      ∑ τ : derangements (Fin m),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin m,
            (1 + ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ))) /
              (1 - ζ ^ (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ))) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hndvd := not_dvd_succ_sub_of_ne (m := m) (Ne.symm (τ.2 j))
    simp only [f, generalTrigCirculantFn_apply, hndvd, ↓reduceIte, one_mul]
  rw [hLHS] at hdet
  have hprod_eval : (∏ i : Fin m,
      circulantFnEigenvalue (m + 1) f ζ
        (((0 : Fin (m + 1)).succAbove i : Fin (m + 1)) : ℤ)) =
      (-1 : ℂ) ^ k * ((((2 * k - 1).doubleFactorial : ℂ)) ^ 2) := by
    let g : ℕ → ℂ := fun i ↦
      if i < k then ((2 * (k - 1 - i) + 1 : ℕ) : ℂ) else -((2 * (i - k) + 1 : ℕ) : ℂ)
    have hterm : ∀ i : Fin m,
        circulantFnEigenvalue (m + 1) f ζ
          (((0 : Fin (m + 1)).succAbove i : Fin (m + 1)) : ℤ) = g (i : ℕ) := by
      intro i
      rw [circulantFnEigenvalue_cayley hm_pos hζ']
      have hsucc : (((0 : Fin (m + 1)).succAbove i : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := by
        simp
      have hne0 : (i : ℕ) + 1 ≠ 0 := by omega
      simp only [hsucc, hne0, ↓reduceIte, g, hm_even]
      split_ifs with hik
      · have hsub : ((k - 1 - (i : ℕ) : ℕ) : ℂ) = (k : ℂ) - 1 - ((i : ℕ) : ℂ) := by
          have hle1 : (i : ℕ) ≤ k - 1 := by omega
          have hle2 : 1 ≤ k := by omega
          push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; ring
        push_cast; rw [hsub]; ring
      · have hsub : (((i : ℕ) - k : ℕ) : ℂ) = ((i : ℕ) : ℂ) - (k : ℂ) := by
          have : k ≤ (i : ℕ) := by omega
          push_cast [Nat.cast_sub this]; ring
        push_cast; rw [hsub]; ring
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Fin.prod_univ_eq_prod_range g, hm_even]
    have hIco : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
      ext x; simp; omega
    rw [hIco, Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp at hx1 hx2; omega)]
    have hodd_prod : ∏ r ∈ Finset.range k, ((2 * r + 1 : ℕ) : ℂ) =
        (((2 * k - 1).doubleFactorial : ℂ)) := by
      have hnat : ∏ r ∈ Finset.range k, (2 * r + 1) = (2 * k - 1).doubleFactorial := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        have h1 : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
        rw [h1, Nat.doubleFactorial_eq_prod_odd, Finset.prod_range_succ']
        simp
      rw [← Nat.cast_prod, hnat]
    have hp1 : ∏ i ∈ Finset.range k, g i = (((2 * k - 1).doubleFactorial : ℂ)) := by
      have hrew : ∀ i ∈ Finset.range k, g i = ((2 * (k - 1 - i) + 1 : ℕ) : ℂ) := by
        intro i hi; simp only [Finset.mem_range] at hi; simp [g, hi]
      rw [Finset.prod_congr rfl hrew, ← hodd_prod]
      refine Finset.prod_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
      · intro r hr; simp at hr; exact ⟨k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hp2 : ∏ i ∈ Finset.Ico k (2 * k), g i =
        (-1 : ℂ) ^ k * (((2 * k - 1).doubleFactorial : ℂ)) := by
      have hrew : ∀ i ∈ Finset.Ico k (2 * k), g i = (-1 : ℂ) * ((2 * (i - k) + 1 : ℕ) : ℂ) := by
        intro i hi; simp only [Finset.mem_Ico] at hi; simp [g, show ¬ i < k by omega]
      rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
        show 2 * k - k = k by omega, ← hodd_prod]
      congr 1
      refine Finset.prod_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
      · intro r hr; simp at hr; exact ⟨r + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hp1, hp2]
    ring
  rw [hdet, hprod_eval, hm_even]
  push_cast
  ring


end SunIdentitiesCirculant

end Papers.arxiv_2206_05021
