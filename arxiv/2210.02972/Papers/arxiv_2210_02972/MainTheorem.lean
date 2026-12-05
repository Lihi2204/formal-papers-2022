module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02972.CorollaryBounds

import PaperLib.GroupTheory.PGroup.SubgroupCount
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Spiga's Explicit Upper Bound on the Number of Subgroups of a Finite Group

This module completes the proof of Theorem 1.1 from Section 4 of Pablo Spiga, *An explicit upper
bound on the number of subgroups of a finite
group* (`arXiv:2210.02972`), together with the $3$-free sharper bound used in the final Burnside
complement case and the elementary abelian $2$-group lower bound from Section 1 showing sharpness
of the leading exponent $\log_2(|R|) / 4$.

## Main declarations

- `Papers.arxiv_2210_02972.natCard_subgroup_le_of_not_three_dvd`: sharper upper bound
  $|\mathrm{Sub}(R)| \le 7.3722 \cdot |R|^{\log_2(|R|) / 4 + 0.9278}$ for every finite group $R$
  with $3 \nmid |R|$.
- `Papers.arxiv_2210_02972.natCard_subgroup_le`: **Theorem 1.1**,
  generalized to every finite group $R$ (including the trivial group):
  $|\mathrm{Sub}(R)| \le 7.3722 \cdot |R|^{\log_2(|R|) / 4 + 1.5315}$.
- `Papers.arxiv_2210_02972.rpow_le_natCard_subgroup_elemAbelian_two`: Section 1 sharpness lower
  bound showing that the rank-$a$ elementary abelian $2$-group
  `Fin a → Multiplicative (ZMod 2)` of order $r = 2^a$ has at least
  $r^{\log_2(r) / 4} = 2^{a^2 / 4}$ subgroups.
- `Papers.arxiv_2210_02972.exists_finset_closure_eq_and_card_le_floor_logb`,
  `Papers.arxiv_2210_02972.natCard_subgroup_le_pow_floor_logb`,
  `Papers.arxiv_2210_02972.natCard_subgroup_le_rpow_logb`: Section 1 chain-length generating-set
  bound $|S| \le \lfloor \log_2 |R| \rfloor$ and naive subgroup upper bounds
  $|\mathrm{Sub}(R)| \le |R|^{\lfloor \log_2 |R| \rfloor} \le |R|^{\log_2 |R|}$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_le_or_le_23`: Equation `(2.2)` (`\eqref{ex}`),
  showing $r \cdot S(p, a) \le p^{a \log_2(r) / 4}$ whenever $p^a \parallel r$ and $p > 23$.
- `Papers.arxiv_2210_02972.sum_natCast_qBinom_eq_subgroupBoundS_of_le_five`: Remark 3.1 exact
  polynomial identity $\sum_{k=0}^a \binom{a}{k}_p = S(p, a)$ for $a \le 5$.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 65–74): `exists_finset_closure_eq_and_card_le_floor_logb`,
    `natCard_subgroup_le_pow_floor_logb`, `natCard_subgroup_le_rpow_logb`,
    `rpow_le_natCard_subgroup_elemAbelian_two`.
  - Section 2 (`\eqref{ex}`, lines 115–116): `mul_subgroupBoundS_le_or_le_23`.
  - Section 3 (Remark `\label{remark1}`, lines 152–157):
    `sum_natCast_qBinom_eq_subgroupBoundS_of_le_five`.
  - Section 1 (Theorem `\label{thrm:main}`, lines 85–87) and Section 4 (`\label{final}`,
    lines 305–395): `natCard_subgroup_le_of_not_three_dvd`, `natCard_subgroup_le`.

## Formalization Notes

None beyond Erratum 1 (`\eqref{variousS}`, `main.tex` line 139) already repaired in
`subgroupBoundS`. Note that in Section 4 (`main.tex` line 389), the identity
$r = r^{1 - \log_2(3)} \cdot 3^{a_i \log_2(r) / 4}$ omits the denominator $4$ in the first
exponent; the correct identity $r = r^{1 - \log_2(3) / 4} \cdot 3^{\log_2(r) / 4}$ is used here.
-/

public section

namespace Papers.arxiv_2210_02972

/-! ### Shared multiplicative and small-order helpers -/

private lemma half_mul_subgroupBoundS_one_eq {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    ((r : ℝ) / 2) * subgroupBoundS p 1 =
      (r : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
        (p : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hcomm : (p : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) =
      (r : ℝ) ^ (Real.logb 2 (p : ℝ) / 4) := by
    have h1 : Real.logb 2 (r : ℝ) / 4 = (1 / 4) * Real.logb 2 (r : ℝ) := by ring
    have h2 : Real.logb 2 (p : ℝ) / 4 = (1 / 4) * Real.logb 2 (p : ℝ) := by ring
    rw [h1, h2, rpow_logb_comm hp0 hr0]
  rw [subgroupBoundS_one, hcomm, ← Real.rpow_add hr0]
  have hexp : 1 - Real.logb 2 (p : ℝ) / 4 + Real.logb 2 (p : ℝ) / 4 = 1 := by ring
  rw [hexp, Real.rpow_one]
  ring

private lemma natCard_subgroup_le_of_card_eq_one {ε : ℝ} {R : Type*} [Group R] [Finite R]
    (h1 : Nat.card R = 1) :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + ε) := by
  have hsub : Subsingleton R := Finite.card_le_one_iff_subsingleton.mp h1.le
  have hsub_sg : Subsingleton (Subgroup R) :=
    ⟨fun H₁ H₂ ↦ by
      ext x
      rw [Subsingleton.elim x 1]
      simp⟩
  have hcard_sg : Nat.card (Subgroup R) = 1 := by
    have : Unique (Subgroup R) := ⟨⟨⊥⟩, fun H ↦ Subsingleton.elim H ⊥⟩
    exact Nat.card_unique
  rw [hcard_sg, h1]
  norm_num

private lemma natCard_subgroup_le_of_card_eq_nine {R : Type*} [Group R] [Finite R]
    (h9 : Nat.card R = 9) :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
  have hS : (Nat.card (Subgroup R) : ℝ) ≤ 6 := by
    have h := natCard_subgroup_le_subgroupBoundS (p := 3) (a := 2) (by decide) (by omega)
    rw [subgroupBoundS_two, Nat.cast_ofNat] at h
    linarith
  rw [h9, Nat.cast_ofNat]
  have hexp : (0 : ℝ) ≤ Real.logb 2 9 / 4 + 1.5315 := by
    have : 0 ≤ Real.logb 2 9 := Real.logb_nonneg (by norm_num) (by norm_num)
    linarith
  have hge1 : (1 : ℝ) ≤ (9 : ℝ) ^ (Real.logb 2 9 / 4 + 1.5315) :=
    Real.one_le_rpow (by norm_num) hexp
  linarith

private lemma natCard_subgroup_le_of_card_eq_54 {R : Type*} [Group R] [Finite R]
    (h54 : Nat.card R = 54) :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
  have hprod : subgroupProdBound 54 = 3024 := by
    rw [subgroupProdBound_def]
    have hpf : (54 : ℕ).primeFactors = ({2, 3} : Finset ℕ) := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, ?_⟩
      · have h54eq : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
        rcases hp.dvd_mul.mp (h54eq ▸ hdvd) with h2 | h27
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h27))
      · rintro (rfl | rfl) <;> decide
    have hf2 : (54 : ℕ).factorization 2 = 1 := by
      have : (54 : ℕ) = 2 ^ 1 * 27 := by norm_num
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    have hf3 : (54 : ℕ).factorization 3 = 3 := by
      have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hpf, Finset.prod_pair (by decide), hf2, hf3, subgroupBoundS_one, subgroupBoundS_three]
    norm_num
  have hle_3024 : (Nat.card (Subgroup R) : ℝ) ≤ 3024 := by
    have h := natCard_subgroup_le_subgroupProdBound (R := R)
    rwa [h54, hprod] at h
  rw [h54, Nat.cast_ofNat]
  have hlog54 : 5 ≤ Real.logb 2 (54 : ℝ) := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    calc (5 : ℝ) = Real.logb 2 32 := by
          rw [h32, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 54 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hpow2 : (54 : ℝ) ^ (2 : ℕ) ≤ (54 : ℝ) ^ (Real.logb 2 54 / 4 + 1.5315) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  nlinarith

/-! ### Shared improved-product assembly for Section 4 -/

private lemma improved_prod_split_bound {R : Type*} [Group R] [Finite R] {J J' : Finset ℕ}
    (hJ : J ⊆ (Nat.card R).primeFactors) (hJ' : J' ⊆ (Nat.card R).primeFactors)
    (hdisj : Disjoint J J')
    (hnorm : ∀ p ∈ J, ∀ P : Subgroup R,
      Nat.card P = p ^ ((Nat.card R).factorization p) →
        P < Subgroup.normalizer (P : Set R))
    (hJ_bound : ∀ p ∈ J,
      ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) ≤
        (Nat.card R : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
          (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            (Real.logb 2 (Nat.card R : ℝ) / 4)))
    (hgood_bound : ∀ p ∈ (Nat.card R).primeFactors \ (J ∪ J'),
      (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) ≤
        (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
          (Real.logb 2 (Nat.card R : ℝ) / 4))) :
    (Nat.card (Subgroup R) : ℝ) ≤
      (Nat.card R : ℝ)⁻¹ *
        (∏ p ∈ J', ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
        (Nat.card R : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
        (∏ p ∈ (Nat.card R).primeFactors \ J',
          (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            (Real.logb 2 (Nat.card R : ℝ) / 4))) := by
  set r := Nat.card R
  have hr_pos : 0 < r := Nat.card_pos
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  let ps := r.primeFactors
  let Rgood := ps \ (J ∪ J')
  have hps_sdiff : ps \ J = J' ∪ Rgood := by
    ext p
    simp only [Rgood, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hp, hpJ⟩
      by_cases hpJ' : p ∈ J'
      · exact Or.inl hpJ'
      · exact Or.inr ⟨hp, fun h ↦ h.elim hpJ hpJ'⟩
    · rintro (hpJ' | ⟨hp, hnot⟩)
      · exact ⟨hJ' hpJ', Finset.disjoint_right.mp hdisj hpJ'⟩
      · exact ⟨hp, fun hpJ ↦ hnot (Or.inl hpJ)⟩
  have hdisj_J'_R : Disjoint J' Rgood := by
    rw [Finset.disjoint_left]
    intro p hpJ' hpR
    exact (Finset.mem_sdiff.mp hpR).2 (Finset.mem_union_right _ hpJ')
  have hps_sdiff_J' : ps \ J' = J ∪ Rgood := by
    ext p
    simp only [Rgood, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hp, hpJ'⟩
      by_cases hpJ : p ∈ J
      · exact Or.inl hpJ
      · exact Or.inr ⟨hp, fun h ↦ h.elim hpJ hpJ'⟩
    · rintro (hpJ | ⟨hp, hnot⟩)
      · exact ⟨hJ hpJ, Finset.disjoint_left.mp hdisj hpJ⟩
      · exact ⟨hp, fun hpJ' ↦ hnot (Or.inr hpJ')⟩
  have hdisj_J_R : Disjoint J Rgood := by
    rw [Finset.disjoint_left]
    intro p hpJ hpR
    exact (Finset.mem_sdiff.mp hpR).2 (Finset.mem_union_left _ hpJ)
  have hJ_prod :
      ∏ p ∈ J, (((r : ℝ) / 2) * subgroupBoundS p (r.factorization p)) ≤
        (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
          ∏ p ∈ J, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    calc ∏ p ∈ J, (((r : ℝ) / 2) * subgroupBoundS p (r.factorization p))
        ≤ ∏ p ∈ J, ((r : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
            (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hJ_bound
          exact mul_nonneg (by positivity)
            (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (hJ hp)).two_le _).le
      _ = (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
            ∏ p ∈ J, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
          rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos hr0]
  have hR_prod :
      ∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p)) ≤
        ∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hgood_bound
    exact mul_nonneg hr0.le
      (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le _).le
  have hJ'_nn : 0 ≤ ∏ p ∈ J', ((r : ℝ) * subgroupBoundS p (r.factorization p)) :=
    Finset.prod_nonneg fun p hp ↦
      mul_nonneg hr0.le (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (hJ' hp)).two_le _).le
  have hJ_nn : 0 ≤ ∏ p ∈ J, (((r : ℝ) / 2) * subgroupBoundS p (r.factorization p)) :=
    Finset.prod_nonneg fun p hp ↦
      mul_nonneg (by positivity)
        (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (hJ hp)).two_le _).le
  have hR_nn : 0 ≤ ∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p)) :=
    Finset.prod_nonneg fun p hp ↦
      mul_nonneg hr0.le
        (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le _).le
  calc (Nat.card (Subgroup R) : ℝ)
      ≤ (r : ℝ)⁻¹ *
          (∏ p ∈ ps \ J, ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ J, (((r : ℝ) / 2) * subgroupBoundS p (r.factorization p))) :=
        natCard_subgroup_le_improved_prod hJ hnorm
    _ = (r : ℝ)⁻¹ *
          (∏ p ∈ J', ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ J, (((r : ℝ) / 2) * subgroupBoundS p (r.factorization p))) := by
        rw [hps_sdiff, Finset.prod_union hdisj_J'_R]; ring
    _ ≤ (r : ℝ)⁻¹ *
          (∏ p ∈ J', ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
          ((r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
            ∏ p ∈ J, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
        refine mul_le_mul ?_ hJ_prod hJ_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hR_prod (mul_nonneg (inv_pos.mpr hr0).le hJ'_nn)
    _ = (r : ℝ)⁻¹ *
          (∏ p ∈ J', ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
          ((∏ p ∈ J, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
            (∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)))) := by
        ring
    _ = (r : ℝ)⁻¹ *
          (∏ p ∈ J', ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
          (∏ p ∈ ps \ J', (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
        rw [← Finset.prod_union hdisj_J_R, ← hps_sdiff_J']

private lemma improved_bound_of_card_J'_le_one {R : Type*} [Group R] [Finite R]
    {J J' : Finset ℕ} {ε : ℝ}
    (hJ : J ⊆ (Nat.card R).primeFactors) (hJ' : J' ⊆ (Nat.card R).primeFactors)
    (hdisj : Disjoint J J') (hJ'_card : J'.card ≤ 1)
    (hnorm : ∀ p ∈ J, ∀ P : Subgroup R,
      Nat.card P = p ^ ((Nat.card R).factorization p) →
        P < Subgroup.normalizer (P : Set R))
    (hJ_bound : ∀ p ∈ J,
      ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) ≤
        (Nat.card R : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
          (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            (Real.logb 2 (Nat.card R : ℝ) / 4)))
    (hgood_bound : ∀ p ∈ (Nat.card R).primeFactors \ (J ∪ J'),
      (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) ≤
        (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
          (Real.logb 2 (Nat.card R : ℝ) / 4)))
    (hsum_le : ∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4) ≤ ε) :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + ε) := by
  set r := Nat.card R
  have hr_pos : 0 < r := Nat.card_pos
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hr_pos)
  have hbase := improved_prod_split_bound hJ hJ' hdisj hnorm hJ_bound hgood_bound
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ'_card with h0 | h1
  · have hJ'_eq : J' = ∅ := Finset.card_eq_zero.mp h0
    rw [hJ'_eq, Finset.prod_empty, mul_one, Finset.sdiff_empty,
      prod_rpow_factorization_eq hr_pos] at hbase
    refine hbase.trans ?_
    have hinv_le : (r : ℝ)⁻¹ ≤ 7.3722 := by
      have : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      linarith
    calc (r : ℝ)⁻¹ * (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
            (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4)
        = (r : ℝ)⁻¹ * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 +
            ∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) := by
          rw [Real.rpow_add hr0]; ring
      _ ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) :=
          mul_le_mul hinv_le (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
            (Real.rpow_nonneg hr0.le _) (by norm_num)
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    have hq_pf : q ∈ r.primeFactors := hJ' (Finset.mem_singleton_self q)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have ha : 1 ≤ r.factorization q :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_pf)
    have hS_le : subgroupBoundS q (r.factorization q) ≤
        7.3722 * (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
      simpa only [mul_div_assoc] using
        subgroupBoundS_le_mul_rpow hq ha hr_pos (Nat.ordProj_dvd r q)
    have hprod_all :
        (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) *
            (∏ p ∈ r.primeFactors \ {q},
              (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) =
          (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
      rw [← Finset.prod_singleton (fun p : ℕ ↦ (p : ℝ) ^ ((r.factorization p : ℝ) *
          (Real.logb 2 (r : ℝ) / 4))) q,
        ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hJ',
        prod_rpow_factorization_eq hr_pos]
    rw [Finset.prod_singleton, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] at hbase
    refine hbase.trans ?_
    calc subgroupBoundS q (r.factorization q) *
            (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
            (∏ p ∈ r.primeFactors \ {q},
              (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)))
        ≤ (7.3722 * (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
            (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
            (∏ p ∈ r.primeFactors \ {q},
              (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg hr0.le _))
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = 7.3722 * ((r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) *
            (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4))) := by
          rw [← hprod_all]; ring
      _ = 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 +
            ∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) := by
          rw [Real.rpow_add hr0]
      _ ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
            (by norm_num)

/-! ### $3$-free sharper upper bound (Section 4, lines 391–393) -/

private lemma natCard_subgroup_le_of_not_three_dvd_aux.{u} (n : ℕ) :
    ∀ (R : Type u) [Group R] [Finite R],
      Nat.card R = n → ¬ 3 ∣ n →
      (Nat.card (Subgroup R) : ℝ) ≤
        7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 0.9278) := by
  refine Nat.strongRecOn n fun n ih R _ _ hcard h3 ↦ ?_
  have hn_pos : 0 < n := hcard ▸ Nat.card_pos
  rcases eq_or_lt_of_le (Nat.one_le_of_lt hn_pos) with h1 | hn2
  · exact natCard_subgroup_le_of_card_eq_one (hcard.trans h1.symm)
  let I := (Nat.card R).primeFactors.filter fun p : ℕ ↦
    (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) * Real.logb 2 (Nat.card R : ℝ) / 4) <
      (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p)
  by_cases halready : (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 0.9278)
  · exact halready
  have hI_cls : ∀ p ∈ I,
      (p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∧ (Nat.card R).factorization p = 1) ∨ p = 2 := by
    intro p hpI
    have hp_pf : p ∈ (Nat.card R).primeFactors := (Finset.mem_filter.mp hpI).1
    have hgt := (Finset.mem_filter.mp hpI).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have ha : 1 ≤ (Nat.card R).factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_pf)
    have hcor := subgroupBoundS_le_or_three_free_or (R := R) (hcard.symm ▸ h3) hp ha
      (Nat.ordProj_dvd (Nat.card R) p) (Nat.coprime_ordCompl hp (Nat.card_pos (α := R)).ne').symm
    rcases hcor with hle | hmain | h517 | h2
    · exact absurd hle (not_le.mpr hgt)
    · exact absurd hmain halready
    · exact Or.inl h517
    · exact Or.inr h2
  let J := I.filter fun p : ℕ ↦ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ)
  let J' := I \ J
  have hJ_sub : J ⊆ (Nat.card R).primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hJ'_sub : J' ⊆ (Nat.card R).primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  by_cases hburn : ∃ p ∈ J, ∃ (hp : p.Prime),
      have : Fact p.Prime := ⟨hp⟩
      ∃ P : Sylow p R, Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)
  · obtain ⟨p, hpJ, hp, P, hnorm⟩ := hburn
    have : Fact p.Prime := ⟨hp⟩
    have hp517 : p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) := (Finset.mem_filter.mp hpJ).2
    have hfac1 : (Nat.card R).factorization p = 1 := by
      rcases hI_cls p (Finset.mem_filter.mp hpJ).1 with ⟨_, h1⟩ | h2
      · exact h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
    have hP_card : Nat.card P = p := by
      rw [P.card_eq_multiplicity, hfac1, pow_one]
    obtain ⟨N, _, hmul, _, _, hsub_le⟩ :=
      exists_normal_complement_natCard_subgroup_le_of_prime P hP_card hnorm
    have hN_pos : 1 ≤ Nat.card N := Nat.one_le_of_lt Nat.card_pos
    have hN_lt : Nat.card N < n := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have h3N : ¬ 3 ∣ Nat.card N := fun hd ↦ h3 (hcard ▸ hmul ▸ dvd_mul_of_dvd_left hd p)
    have hIH := ih (Nat.card N) hN_lt N rfl h3N
    have hstep := burnside_step_rpow_le hp517 hN_pos (ε := 0.9278) le_rfl
    have hcard_eq : p * Nat.card N = Nat.card R := by linarith
    calc (Nat.card (Subgroup R) : ℝ)
        ≤ ((Nat.card (Subgroup N) * (1 + Nat.card N) : ℕ) : ℝ) := by exact_mod_cast hsub_le
      _ = (Nat.card (Subgroup N) : ℝ) * (1 + (Nat.card N : ℝ)) := by push_cast; ring
      _ ≤ (7.3722 * (Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 0.9278)) *
            (1 + (Nat.card N : ℝ)) :=
          mul_le_mul_of_nonneg_right hIH (by positivity)
      _ = 7.3722 * ((Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 0.9278) *
            (1 + (Nat.card N : ℝ))) := by ring
      _ ≤ 7.3722 * (((p * Nat.card N : ℕ) : ℝ) ^
            (Real.logb 2 ((p * Nat.card N : ℕ) : ℝ) / 4 + 0.9278)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 0.9278) := by
          rw [hcard_eq]
  · -- Every p in J has strictly growing Sylow normalizer, and J' ⊆ {2}
    have hnorm_J : ∀ p ∈ J, ∀ Q : Subgroup R,
        Nat.card Q = p ^ ((Nat.card R).factorization p) →
          Q < Subgroup.normalizer (Q : Set R) := by
      intro p hpJ Q hQ
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hJ_sub hpJ)
      have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p R := default
      have hnot_le : ¬ Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R) :=
        fun hle ↦ hburn ⟨p, hpJ, hp, P, hle⟩
      have hlt : (P : Subgroup R) < Subgroup.normalizer (P : Set R) :=
        lt_of_le_of_ne Subgroup.le_normalizer fun heq ↦ hnot_le heq.symm.le
      exact lt_normalizer_of_exists_sylow_lt_normalizer ⟨P, hlt⟩ hQ
    have hJ_bound : ∀ p ∈ J,
        ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) ≤
          (Nat.card R : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
            (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
              (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
      intro p hpJ
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hJ_sub hpJ)
      have hp517 : p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) := (Finset.mem_filter.mp hpJ).2
      have hfac1 : (Nat.card R).factorization p = 1 := by
        rcases hI_cls p (Finset.mem_filter.mp hpJ).1 with ⟨_, h1⟩ | h2
        · exact h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
      rw [hfac1, Nat.cast_one, one_mul, half_mul_subgroupBoundS_one_eq hp Nat.card_pos]
    have hgood : ∀ p ∈ (Nat.card R).primeFactors \ (J ∪ J'),
        (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) ≤
          (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
      intro p hp
      have hp_pf := (Finset.mem_sdiff.mp hp).1
      have hp_not : p ∉ I := by
        intro hpI
        have hmem : p ∈ J ∪ J' := by
          by_cases hJmem : p ∈ J
          · exact Finset.mem_union_left _ hJmem
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpI, hJmem⟩)
        exact (Finset.mem_sdiff.mp hp).2 hmem
      have hnot_lt : ¬ (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            Real.logb 2 (Nat.card R : ℝ) / 4) <
          (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) :=
        fun hlt ↦ hp_not (Finset.mem_filter.mpr ⟨hp_pf, hlt⟩)
      simpa only [mul_div_assoc] using not_lt.mp hnot_lt
    have hJ'_sub2 : J' ⊆ ({2} : Finset ℕ) := by
      intro p hp
      have hpI := (Finset.mem_sdiff.mp hp).1
      have hpnotJ := (Finset.mem_sdiff.mp hp).2
      rcases hI_cls p hpI with ⟨hp517, _⟩ | rfl
      · exact absurd (Finset.mem_filter.mpr ⟨hpI, hp517⟩) hpnotJ
      · exact Finset.mem_singleton_self 2
    have hJ'_card : J'.card ≤ 1 := (Finset.card_le_card hJ'_sub2).trans (by decide)
    have hJ_sub517 : J ⊆ ({5, 7, 11, 13, 17} : Finset ℕ) :=
      fun p hpJ ↦ (Finset.mem_filter.mp hpJ).2
    exact improved_bound_of_card_J'_le_one hJ_sub hJ'_sub Finset.disjoint_sdiff hJ'_card
      hnorm_J hJ_bound hgood (sum_one_sub_logb_div_four_le_09278 hJ_sub517)

/-- **Sharper $3$-free subgroup count bound**: every finite group $R$ whose order is not divisible
by $3$ has at most $7.3722 \cdot |R|^{\log_2(|R|) / 4 + 0.9278}$ subgroups. -/
theorem natCard_subgroup_le_of_not_three_dvd {R : Type*} [Group R] [Finite R]
    (h3 : ¬ 3 ∣ Nat.card R) :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 0.9278) :=
  natCard_subgroup_le_of_not_three_dvd_aux (Nat.card R) R rfl h3

/-! ### Main Theorem -/

private lemma natCard_subgroup_le_aux.{u} (n : ℕ) :
    ∀ (R : Type u) [Group R] [Finite R],
      Nat.card R = n →
      (Nat.card (Subgroup R) : ℝ) ≤
        7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
  refine Nat.strongRecOn n fun n ih R _ _ hcard ↦ ?_
  have hn_pos : 0 < n := hcard ▸ Nat.card_pos
  rcases eq_or_lt_of_le (Nat.one_le_of_lt hn_pos) with h1 | hn2
  · exact natCard_subgroup_le_of_card_eq_one (hcard.trans h1.symm)
  by_cases halready : (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315)
  · exact halready
  let I := (Nat.card R).primeFactors.filter fun p : ℕ ↦
    (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) * Real.logb 2 (Nat.card R : ℝ) / 4) <
      (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p)
  have hI_cls : ∀ p ∈ I,
      (p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∧ (Nat.card R).factorization p = 1) ∨
        (p = 3 ∧ (Nat.card R).factorization p ≤ 3) ∨
        p = 2 := by
    intro p hpI
    have hp_pf : p ∈ (Nat.card R).primeFactors := (Finset.mem_filter.mp hpI).1
    have hgt := (Finset.mem_filter.mp hpI).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have ha : 1 ≤ (Nat.card R).factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_pf)
    have hcor := subgroupBoundS_le_or_main_or (R := R) hp ha
      (Nat.ordProj_dvd (Nat.card R) p) (Nat.coprime_ordCompl hp (Nat.card_pos (α := R)).ne').symm
    rcases hcor with hle | hmain | h517 | h3 | h2
    · exact absurd hle (not_le.mpr hgt)
    · exact absurd hmain halready
    · exact Or.inl h517
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h2)
  let J := I.filter fun p : ℕ ↦
    p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∨ (p = 3 ∧ (Nat.card R).factorization 3 = 2)
  let J' := I \ J
  have hJ_sub : J ⊆ (Nat.card R).primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hJ'_sub : J' ⊆ (Nat.card R).primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hJ_sub317 : J ⊆ ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    intro p hpJ
    rcases (Finset.mem_filter.mp hpJ).2 with hp517 | ⟨rfl, _⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517 ⊢; omega
    · decide
  by_cases hburn : ∃ p ∈ J, ∃ (hp : p.Prime),
      have : Fact p.Prime := ⟨hp⟩
      ∃ P : Sylow p R, Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)
  · obtain ⟨p, hpJ, hp, P, hnorm⟩ := hburn
    have : Fact p.Prime := ⟨hp⟩
    rcases (Finset.mem_filter.mp hpJ).2 with hp517 | ⟨rfl, hfac3⟩
    · have hfac1 : (Nat.card R).factorization p = 1 := by
        rcases hI_cls p (Finset.mem_filter.mp hpJ).1 with ⟨_, h1⟩ | ⟨h3, _⟩ | h2
        · exact h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
      have hP_card : Nat.card P = p := by rw [P.card_eq_multiplicity, hfac1, pow_one]
      obtain ⟨N, _, hmul, _, _, hsub_le⟩ :=
        exists_normal_complement_natCard_subgroup_le_of_prime P hP_card hnorm
      have hN_pos : 1 ≤ Nat.card N := Nat.one_le_of_lt Nat.card_pos
      have hN_lt : Nat.card N < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hIH := ih (Nat.card N) hN_lt N rfl
      have hstep := burnside_step_rpow_le hp517 hN_pos (ε := 1.5315) (by norm_num)
      have hcard_eq : p * Nat.card N = Nat.card R := by linarith
      calc (Nat.card (Subgroup R) : ℝ)
          ≤ ((Nat.card (Subgroup N) * (1 + Nat.card N) : ℕ) : ℝ) := by exact_mod_cast hsub_le
        _ = (Nat.card (Subgroup N) : ℝ) * (1 + (Nat.card N : ℝ)) := by push_cast; ring
        _ ≤ (7.3722 * (Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 1.5315)) *
              (1 + (Nat.card N : ℝ)) :=
            mul_le_mul_of_nonneg_right hIH (by positivity)
        _ = 7.3722 * ((Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 1.5315) *
              (1 + (Nat.card N : ℝ))) := by ring
        _ ≤ 7.3722 * (((p * Nat.card N : ℕ) : ℝ) ^
              (Real.logb 2 ((p * Nat.card N : ℕ) : ℝ) / 4 + 1.5315)) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
            rw [hcard_eq]
    · have hP_card : Nat.card P = 9 := by rw [P.card_eq_multiplicity, hfac3]; norm_num
      obtain ⟨N, _, hmul, _, _, hsub_le⟩ :=
        exists_normal_complement_natCard_subgroup_le_of_card_eq_nine P hP_card hnorm
      have hN_pos : 1 ≤ Nat.card N := Nat.one_le_of_lt Nat.card_pos
      have hN_lt : Nat.card N < n := by nlinarith
      have hIH := ih (Nat.card N) hN_lt N rfl
      have hstep := burnside_step_nine_rpow_le hN_pos
      have hcard_eq : 9 * Nat.card N = Nat.card R := by linarith
      calc (Nat.card (Subgroup R) : ℝ)
          ≤ ((Nat.card (Subgroup N) * (1 + 5 * Nat.card N) : ℕ) : ℝ) := by exact_mod_cast hsub_le
        _ = (Nat.card (Subgroup N) : ℝ) * (1 + 5 * (Nat.card N : ℝ)) := by push_cast; ring
        _ ≤ (7.3722 * (Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 1.5315)) *
              (1 + 5 * (Nat.card N : ℝ)) :=
            mul_le_mul_of_nonneg_right hIH (by positivity)
        _ = 7.3722 * ((Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 1.5315) *
              (1 + 5 * (Nat.card N : ℝ))) := by ring
        _ ≤ 7.3722 * (((9 * Nat.card N : ℕ) : ℝ) ^
              (Real.logb 2 ((9 * Nat.card N : ℕ) : ℝ) / 4 + 1.5315)) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
            rw [hcard_eq]
  · -- Every p in J has strictly growing Sylow normalizer
    by_cases h9 : Nat.card R = 9
    · exact natCard_subgroup_le_of_card_eq_nine h9
    have hnorm_J : ∀ p ∈ J, ∀ Q : Subgroup R,
        Nat.card Q = p ^ ((Nat.card R).factorization p) →
          Q < Subgroup.normalizer (Q : Set R) := by
      intro p hpJ Q hQ
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hJ_sub hpJ)
      have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p R := default
      have hnot_le : ¬ Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R) :=
        fun hle ↦ hburn ⟨p, hpJ, hp, P, hle⟩
      have hlt : (P : Subgroup R) < Subgroup.normalizer (P : Set R) :=
        lt_of_le_of_ne Subgroup.le_normalizer fun heq ↦ hnot_le heq.symm.le
      exact lt_normalizer_of_exists_sylow_lt_normalizer ⟨P, hlt⟩ hQ
    have hJ_bound : ∀ p ∈ J,
        ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) ≤
          (Nat.card R : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
            (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
              (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
      intro p hpJ
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hJ_sub hpJ)
      rcases (Finset.mem_filter.mp hpJ).2 with hp517 | ⟨rfl, hfac3⟩
      · have hfac1 : (Nat.card R).factorization p = 1 := by
          rcases hI_cls p (Finset.mem_filter.mp hpJ).1 with ⟨_, h1⟩ | ⟨h3, _⟩ | h2
          · exact h1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp517; omega
        rw [hfac1, Nat.cast_one, one_mul, half_mul_subgroupBoundS_one_eq hp Nat.card_pos]
      · have h9dvd : 9 ∣ Nat.card R := by
          have := Nat.ordProj_dvd (Nat.card R) 3
          rwa [hfac3] at this
        have hr16 : 16 ≤ Nat.card R := by
          obtain ⟨k, hk⟩ := h9dvd
          have hk_pos : 1 ≤ k := by
            have := Nat.card_pos (α := R); omega
          have hk2 : 2 ≤ k := by omega
          omega
        rw [hfac3]
        simpa only [Nat.cast_ofNat, mul_div_assoc] using half_mul_subgroupBoundS_three_two_le hr16
    have hgood : ∀ p ∈ (Nat.card R).primeFactors \ (J ∪ J'),
        (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) ≤
          (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
      intro p hp
      have hp_pf := (Finset.mem_sdiff.mp hp).1
      have hp_not : p ∉ I := by
        intro hpI
        have hmem : p ∈ J ∪ J' := by
          by_cases hJmem : p ∈ J
          · exact Finset.mem_union_left _ hJmem
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpI, hJmem⟩)
        exact (Finset.mem_sdiff.mp hp).2 hmem
      have hnot_lt : ¬ (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
            Real.logb 2 (Nat.card R : ℝ) / 4) <
          (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) :=
        fun hlt ↦ hp_not (Finset.mem_filter.mpr ⟨hp_pf, hlt⟩)
      simpa only [mul_div_assoc] using not_lt.mp hnot_lt
    have hJ'_sub23 : J' ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      have hpI := (Finset.mem_sdiff.mp hp).1
      have hpnotJ := (Finset.mem_sdiff.mp hp).2
      rcases hI_cls p hpI with ⟨hp517, _⟩ | ⟨rfl, _⟩ | rfl
      · exact absurd (Finset.mem_filter.mpr ⟨hpI, Or.inl hp517⟩) hpnotJ
      · decide
      · decide
    rcases le_or_gt J'.card 1 with hJ'_le1 | hJ'_gt1
    · exact improved_bound_of_card_J'_le_one hJ_sub hJ'_sub Finset.disjoint_sdiff hJ'_le1
        hnorm_J hJ_bound hgood (sum_one_sub_logb_div_four_le hJ_sub317)
    · -- J' = {2, 3}, so 3 ∉ J and factorization 3 ∈ {1, 3}
      have hJ'_eq : J' = ({2, 3} : Finset ℕ) := by
        have hcard2 : ({2, 3} : Finset ℕ).card = 2 := by decide
        exact Finset.eq_of_subset_of_card_le hJ'_sub23 (by omega)
      have h2_mem : 2 ∈ J' := hJ'_eq ▸ (by decide)
      have h3_mem : 3 ∈ J' := hJ'_eq ▸ (by decide)
      have h3_notJ : 3 ∉ J := Finset.disjoint_right.mp Finset.disjoint_sdiff h3_mem
      have hJ_sub517 : J ⊆ ({5, 7, 11, 13, 17} : Finset ℕ) := by
        intro p hpJ
        have hp317 := hJ_sub317 hpJ
        have hp3 : p ≠ 3 := fun h ↦ h3_notJ (h ▸ hpJ)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp317 ⊢
        omega
      have h3_I : 3 ∈ I := (Finset.mem_sdiff.mp h3_mem).1
      have h3_pf : 3 ∈ (Nat.card R).primeFactors := hJ'_sub h3_mem
      have h2_pf : 2 ∈ (Nat.card R).primeFactors := hJ'_sub h2_mem
      have hfac3_pos : 1 ≤ (Nat.card R).factorization 3 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h3_pf)
      have hfac3_le3 : (Nat.card R).factorization 3 ≤ 3 := by
        rcases hI_cls 3 h3_I with ⟨h517, _⟩ | ⟨_, hle3⟩ | h2
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at h517; omega
        · exact hle3
        · omega
      have hfac3_ne2 : (Nat.card R).factorization 3 ≠ 2 := fun h2 ↦
        h3_notJ (Finset.mem_filter.mpr ⟨h3_I, Or.inr ⟨rfl, h2⟩⟩)
      have hfac3_cases : (Nat.card R).factorization 3 = 1 ∨ (Nat.card R).factorization 3 = 3 := by
        omega
      rcases hfac3_cases with hfac3_1 | hfac3_3
      · -- a_3 = 1: split on whether Sylow 3-subgroup is self-normalizing
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        let P3 : Sylow 3 R := default
        have hP3_card : Nat.card P3 = 3 := by rw [P3.card_eq_multiplicity, hfac3_1, pow_one]
        by_cases hself : Subgroup.normalizer (P3 : Set R) ≤ (P3 : Subgroup R)
        · -- Burnside 3-complement + 3-free sharper bound
          obtain ⟨N, _, hmul, _, h3N, hsub_le⟩ :=
            exists_normal_complement_natCard_subgroup_le_of_prime P3 hP3_card hself
          have hN_pos : 1 ≤ Nat.card N := Nat.one_le_of_lt Nat.card_pos
          have hN_bound := natCard_subgroup_le_of_not_three_dvd (R := N) h3N
          have hstep := burnside_step_three_rpow_le hN_pos
          have hcard_eq : 3 * Nat.card N = Nat.card R := by linarith
          calc (Nat.card (Subgroup R) : ℝ)
              ≤ ((Nat.card (Subgroup N) * (1 + Nat.card N) : ℕ) : ℝ) := by exact_mod_cast hsub_le
            _ = (Nat.card (Subgroup N) : ℝ) * (1 + (Nat.card N : ℝ)) := by push_cast; ring
            _ ≤ (7.3722 * (Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 0.9278)) *
                  (1 + (Nat.card N : ℝ)) :=
                mul_le_mul_of_nonneg_right hN_bound (by positivity)
            _ = 7.3722 * ((Nat.card N : ℝ) ^ (Real.logb 2 (Nat.card N : ℝ) / 4 + 0.9278) *
                  (1 + (Nat.card N : ℝ))) := by ring
            _ ≤ 7.3722 * (((3 * Nat.card N : ℕ) : ℝ) ^
                  (Real.logb 2 ((3 * Nat.card N : ℕ) : ℝ) / 4 + 1.5315)) :=
                mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = 7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) := by
                rw [hcard_eq]
        · -- P3 < N_R(P3): move 3 from J' into J and leave J'_ext = {2}
          have hP3_lt : (P3 : Subgroup R) < Subgroup.normalizer (P3 : Set R) :=
            lt_of_le_of_ne Subgroup.le_normalizer fun heq ↦ hself heq.symm.le
          let J_ext := insert 3 J
          let J'_ext : Finset ℕ := {2}
          have hJ_ext_sub : J_ext ⊆ (Nat.card R).primeFactors :=
            Finset.insert_subset h3_pf hJ_sub
          have hJ'_ext_sub : J'_ext ⊆ (Nat.card R).primeFactors :=
            Finset.singleton_subset_iff.mpr h2_pf
          have hdisj_ext : Disjoint J_ext J'_ext := by
            rw [Finset.disjoint_singleton_right]
            intro h2in
            rcases Finset.mem_insert.mp h2in with h23 | h2J
            · omega
            · exact Finset.disjoint_left.mp Finset.disjoint_sdiff h2J h2_mem
          have hnorm_ext : ∀ p ∈ J_ext, ∀ Q : Subgroup R,
              Nat.card Q = p ^ ((Nat.card R).factorization p) →
                Q < Subgroup.normalizer (Q : Set R) := by
            intro p hp Q hQ
            rcases Finset.mem_insert.mp hp with rfl | hpJ
            · exact lt_normalizer_of_exists_sylow_lt_normalizer ⟨P3, hP3_lt⟩ hQ
            · exact hnorm_J p hpJ Q hQ
          have hbound_ext : ∀ p ∈ J_ext,
              ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) ≤
                (Nat.card R : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
                  (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
                    (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hpJ
            · rw [hfac3_1, Nat.cast_one, one_mul,
                half_mul_subgroupBoundS_one_eq (by decide) Nat.card_pos]
            · exact hJ_bound p hpJ
          have hunion_eq : J_ext ∪ J'_ext = J ∪ J' := by
            ext p
            simp only [J_ext, J'_ext, hJ'_eq, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            tauto
          have hgood_ext : ∀ p ∈ (Nat.card R).primeFactors \ (J_ext ∪ J'_ext),
              (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) ≤
                (p : ℝ) ^ (((Nat.card R).factorization p : ℝ) *
                  (Real.logb 2 (Nat.card R : ℝ) / 4)) := by
            rw [hunion_eq]; exact hgood
          have hJ_ext_317 : J_ext ⊆ ({3, 5, 7, 11, 13, 17} : Finset ℕ) :=
            Finset.insert_subset (by decide) hJ_sub317
          exact improved_bound_of_card_J'_le_one hJ_ext_sub hJ'_ext_sub hdisj_ext (by decide)
            hnorm_ext hbound_ext hgood_ext (sum_one_sub_logb_div_four_le hJ_ext_317)
      · -- a_3 = 3: either r = 54 or r >= 68
        rcases lt_or_ge (Nat.card R) 68 with hr68 | hr68
        · have h2dvd : 2 ∣ Nat.card R := Nat.dvd_of_mem_primeFactors h2_pf
          have h27dvd : 27 ∣ Nat.card R := by
            have := Nat.ordProj_dvd (Nat.card R) 3
            rwa [hfac3_3] at this
          have h54dvd : 54 ∣ Nat.card R :=
            (by decide : (2 : ℕ).Coprime 27).mul_dvd_of_dvd_of_dvd h2dvd h27dvd
          obtain ⟨k, hk⟩ := h54dvd
          have hk_pos : 1 ≤ k := by have := Nat.card_pos (α := R); omega
          have h54 : Nat.card R = 54 := by omega
          exact natCard_subgroup_le_of_card_eq_54 h54
        · set r := Nat.card R
          have hr_pos : 0 < r := Nat.card_pos
          have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hr_pos)
          have hbase := improved_prod_split_bound hJ_sub hJ'_sub Finset.disjoint_sdiff
            hnorm_J hJ_bound hgood
          have h2_fac : 1 ≤ r.factorization 2 :=
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2_pf)
          have hS2 : subgroupBoundS 2 (r.factorization 2) ≤
              7.3722 * (2 : ℝ) ^ ((r.factorization 2 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
            simpa only [mul_div_assoc, Nat.cast_ofNat] using
              subgroupBoundS_le_mul_rpow Nat.prime_two h2_fac hr_pos (Nat.ordProj_dvd r 2)
          have hS3 : (r : ℝ) * subgroupBoundS 3 (r.factorization 3) ≤
              (r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) *
                (3 : ℝ) ^ ((r.factorization 3 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
            rw [hfac3_3]
            simpa only [Nat.cast_ofNat, mul_div_assoc] using mul_subgroupBoundS_three_three_le hr68
          have hprod_all :
              ((2 : ℝ) ^ ((r.factorization 2 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) *
                (3 : ℝ) ^ ((r.factorization 3 : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
                (∏ p ∈ r.primeFactors \ ({2, 3} : Finset ℕ),
                  (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) =
                (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
            have h23_prod :
                ∏ p ∈ ({2, 3} : Finset ℕ),
                  (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) =
                (2 : ℝ) ^ ((r.factorization 2 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) *
                  (3 : ℝ) ^ ((r.factorization 3 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
              rw [Finset.prod_pair (by decide), Nat.cast_ofNat, Nat.cast_ofNat]
            rw [← h23_prod, ← Finset.prod_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (hJ'_eq ▸ hJ'_sub),
              prod_rpow_factorization_eq hr_pos]
          have hsum_J : ∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4) ≤ 0.9278 :=
            sum_one_sub_logb_div_four_le_09278 hJ_sub517
          rw [hJ'_eq, Finset.prod_pair (by decide)] at hbase
          have hcancel : (r : ℝ)⁻¹ * (((r : ℝ) * subgroupBoundS 2 (r.factorization 2)) *
              ((r : ℝ) * subgroupBoundS 3 (r.factorization 3))) =
              subgroupBoundS 2 (r.factorization 2) *
                ((r : ℝ) * subgroupBoundS 3 (r.factorization 3)) := by
            rw [← mul_assoc ((r : ℝ)⁻¹), ← mul_assoc ((r : ℝ)⁻¹), inv_mul_cancel₀ hr0.ne', one_mul]
          rw [hcancel] at hbase
          refine hbase.trans ?_
          have h23_le :
              subgroupBoundS 2 (r.factorization 2) *
                  ((r : ℝ) * subgroupBoundS 3 (r.factorization 3)) ≤
                (7.3722 * (2 : ℝ) ^ ((r.factorization 2 : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
                  ((r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) *
                    (3 : ℝ) ^ ((r.factorization 3 : ℝ) * (Real.logb 2 (r : ℝ) / 4))) :=
            mul_le_mul hS2 hS3 (mul_nonneg hr0.le (subgroupBoundS_pos (by decide) _).le)
              (by positivity)
          calc subgroupBoundS 2 (r.factorization 2) *
                  ((r : ℝ) * subgroupBoundS 3 (r.factorization 3)) *
                  (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
                  (∏ p ∈ r.primeFactors \ ({2, 3} : Finset ℕ),
                    (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)))
              ≤ ((7.3722 * (2 : ℝ) ^ ((r.factorization 2 : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
                    ((r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) *
                      (3 : ℝ) ^ ((r.factorization 3 : ℝ) * (Real.logb 2 (r : ℝ) / 4)))) *
                  (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)) *
                  (∏ p ∈ r.primeFactors \ ({2, 3} : Finset ℕ),
                    (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h23_le (Real.rpow_nonneg hr0.le _))
                  (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = 7.3722 * ((r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) *
                  ((r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) *
                    (r : ℝ) ^ (∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4)))) := by
                rw [← hprod_all]; ring
            _ = 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 +
                  (((1.5315 : ℝ) - 0.9278) + ∑ p ∈ J, (1 - Real.logb 2 (p : ℝ) / 4))) := by
                rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
            _ ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1.5315) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (by norm_num)

/-- Every finite group $R$ (including the trivial group) has at most
$7.3722 \cdot |R|^{\frac{\log_2 |R|}{4} + 1.5315}$ subgroups. -/
theorem natCard_subgroup_le {R : Type*} [Group R] [Finite R] :
    (Nat.card (Subgroup R) : ℝ) ≤
      7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) :=
  natCard_subgroup_le_aux (Nat.card R) R rfl

/-! ### Sharpness lower bound on elementary abelian $2$-groups -/

/-- For every $a \in \mathbb{N}$, the rank-$a$ elementary abelian $2$-group
$E_{2, a} = (\mathbb{Z} / 2\mathbb{Z})^a$ of order $r = 2^a$ has at least
$r^{\log_2(r) / 4} = 2^{a^2 / 4}$ subgroups. -/
theorem rpow_le_natCard_subgroup_elemAbelian_two (a : ℕ) :
    (Nat.card (Fin a → Multiplicative (ZMod 2)) : ℝ) ^
        (Real.logb 2 (Nat.card (Fin a → Multiplicative (ZMod 2)) : ℝ) / 4) ≤
      (Nat.card (Subgroup (Fin a → Multiplicative (ZMod 2))) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Fin a → Multiplicative (ZMod 2)) = 2 ^ a := by
    rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
  have hbase :
      (Nat.card (Fin a → Multiplicative (ZMod 2)) : ℝ) ^
          (Real.logb 2 (Nat.card (Fin a → Multiplicative (ZMod 2)) : ℝ) / 4) =
        (2 : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, ← Real.rpow_natCast (2 : ℝ) a,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hbase, Subgroup.natCard_subgroup_elemAbelian (p := 2) a, Nat.cast_sum]
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · have hm_mem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    have hexp : (((2 * m : ℕ) : ℝ) ^ 2 / 4) = ((m * (2 * m - m) : ℕ) : ℝ) := by
      have hsub : 2 * m - m = m := by omega
      rw [hsub]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
    calc (2 : ℝ) ^ (m * (2 * m - m))
        ≤ ((qBinom 2 (2 * m) m : ℕ) : ℝ) := by
          simpa only [Nat.cast_ofNat] using
            natCast_pow_mul_sub_le_qBinom (q := 2) (n := 2 * m) (r := m) (by decide) (by omega)
      _ ≤ ∑ k ∈ Finset.range (2 * m + 1), ((qBinom 2 (2 * m) k : ℕ) : ℝ) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hm_mem
  · have hm_mem : m ∈ Finset.range (2 * m + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hm1_mem : m + 1 ∈ Finset.range (2 * m + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hpair_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hq1 : (2 : ℝ) ^ (m * (m + 1)) ≤ ((qBinom 2 (2 * m + 1) m : ℕ) : ℝ) := by
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      simpa only [hsub, Nat.cast_ofNat] using
        natCast_pow_mul_sub_le_qBinom (q := 2) (n := 2 * m + 1) (r := m)
          (by decide) (by omega)
    have hq2 : (2 : ℝ) ^ (m * (m + 1)) ≤ ((qBinom 2 (2 * m + 1) (m + 1) : ℕ) : ℝ) := by
      have hsub : 2 * m + 1 - (m + 1) = m := by omega
      have hmul : (m + 1) * m = m * (m + 1) := mul_comm _ _
      simpa only [hsub, hmul, Nat.cast_ofNat] using
        natCast_pow_mul_sub_le_qBinom (q := 2) (n := 2 * m + 1) (r := m + 1)
          (by decide) (by omega)
    have hexp_le : (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4) ≤ ((m * (m + 1) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4)
        ≤ (2 : ℝ) ^ ((m * (m + 1) + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ (m * (m + 1)) + (2 : ℝ) ^ (m * (m + 1)) := by
          rw [Real.rpow_natCast, pow_succ]; ring
      _ ≤ ((qBinom 2 (2 * m + 1) m : ℕ) : ℝ) + ((qBinom 2 (2 * m + 1) (m + 1) : ℕ) : ℝ) :=
          add_le_add hq1 hq2
      _ = ∑ k ∈ ({m, m + 1} : Finset ℕ), ((qBinom 2 (2 * m + 1) k : ℕ) : ℝ) := by
          rw [Finset.sum_pair (by omega : m ≠ m + 1)]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 1 + 1), ((qBinom 2 (2 * m + 1) k : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ Nat.cast_nonneg _

/-! ### Additional explicit formulas from Sections 1–3 -/

private lemma exists_finset_sup_closure_eq_aux {R : Type*} [Group R] [Finite R]
    (H : Subgroup R) :
    ∀ n : ℕ, ∀ K : Subgroup R, K ≤ H → Nat.card H - Nat.card K = n →
      ∃ S : Finset R, K ⊔ Subgroup.closure (S : Set R) = H ∧
        2 ^ S.card * Nat.card K ≤ Nat.card H := by
  classical
  intro n
  refine Nat.strongRecOn n fun n ih K hKH hdiff ↦ ?_
  by_cases hHK : H ≤ K
  · refine ⟨∅, ?_, ?_⟩
    · simp [le_antisymm hKH hHK]
    · simpa using Subgroup.card_le_of_le hKH
  · have hex : ∃ x ∈ H, x ∉ K := by
      by_contra hall
      push Not at hall
      exact hHK hall
    obtain ⟨x, hxH, hxK⟩ := hex
    let K' : Subgroup R := K ⊔ Subgroup.zpowers x
    have hK'H : K' ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hxH)
    have hKK' : K < K' := lt_of_le_of_ne le_sup_left fun heq ↦
      hxK (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
    have hlt_card : Nat.card K < Nat.card K' := Subgroup.card_lt_of_lt hKK'
    have hle_H : Nat.card K' ≤ Nat.card H := Subgroup.card_le_of_le hK'H
    obtain ⟨d, hd⟩ : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le le_sup_left
    have hK_pos : 0 < Nat.card K := Nat.card_pos
    have hd2 : 2 ≤ d := by nlinarith
    have h2K : 2 * Nat.card K ≤ Nat.card K' := by
      rw [hd, mul_comm 2]
      exact Nat.mul_le_mul_left _ hd2
    have hdiff_lt : Nat.card H - Nat.card K' < n := by omega
    obtain ⟨T, hT_eq, hT_card⟩ := ih (Nat.card H - Nat.card K') hdiff_lt K' hK'H rfl
    refine ⟨insert x T, ?_, ?_⟩
    · apply le_antisymm
      · refine sup_le hKH ((Subgroup.closure_le H).mpr ?_)
        intro y hy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hyT
        · exact hxH
        · exact hT_eq ▸ Subgroup.mem_sup_right (Subgroup.subset_closure hyT)
      · rw [← hT_eq]
        refine sup_le (sup_le le_sup_left ?_) ?_
        · rw [Subgroup.zpowers_le]
          refine Subgroup.mem_sup_right (Subgroup.subset_closure ?_)
          rw [Finset.coe_insert]
          exact Set.mem_insert x (T : Set R)
        · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
          rw [Finset.coe_insert]
          exact Set.subset_insert x (T : Set R)
    · calc 2 ^ (insert x T).card * Nat.card K
          ≤ 2 ^ (T.card + 1) * Nat.card K :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
              (Finset.card_insert_le x T))
        _ = 2 ^ T.card * (2 * Nat.card K) := by rw [pow_succ]; ring
        _ ≤ 2 ^ T.card * Nat.card K' := Nat.mul_le_mul_left _ h2K
        _ ≤ Nat.card H := hT_card

/-- Every subgroup $H$ of a finite group $R$ is generated by a finite subset $S \subseteq R$ of
cardinality at most $\lfloor \log_2 |R| \rfloor$. -/
theorem exists_finset_closure_eq_and_card_le_floor_logb {R : Type*} [Group R] [Finite R]
    (H : Subgroup R) :
    ∃ S : Finset R, Subgroup.closure (S : Set R) = H ∧
      S.card ≤ ⌊Real.logb 2 (Nat.card R : ℝ)⌋₊ := by
  obtain ⟨S, hS_eq, hS_pow⟩ :=
    exists_finset_sup_closure_eq_aux H (Nat.card H - Nat.card (⊥ : Subgroup R)) ⊥ bot_le rfl
  rw [bot_sup_eq] at hS_eq
  have hbot_card : Nat.card (⊥ : Subgroup R) = 1 := by
    have : Unique (⊥ : Subgroup R) :=
      ⟨⟨1⟩, fun x ↦ Subtype.ext (Subgroup.mem_bot.mp x.2)⟩
    exact Nat.card_unique
  rw [hbot_card, mul_one] at hS_pow
  have hpow_R : 2 ^ S.card ≤ Nat.card R :=
    hS_pow.trans (Subgroup.card_le_of_le (le_top : H ≤ ⊤) |>.trans <| by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv])
  have hpow_real : (2 : ℝ) ^ S.card ≤ (Nat.card R : ℝ) := by exact_mod_cast hpow_R
  have hcard_le_log : (S.card : ℝ) ≤ Real.logb 2 (Nat.card R : ℝ) := by
    calc (S.card : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ S.card) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (Nat.card R : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
  exact ⟨S, hS_eq, Nat.le_floor hcard_le_log⟩

/-- Every finite group $R$ of order $r$ has at most $r^{\lfloor \log_2 r \rfloor}$ subgroups. -/
theorem natCard_subgroup_le_pow_floor_logb {R : Type*} [Group R] [Finite R] :
    Nat.card (Subgroup R) ≤ (Nat.card R) ^ ⌊Real.logb 2 (Nat.card R : ℝ)⌋₊ := by
  classical
  have : Finite (Subgroup R) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let m := ⌊Real.logb 2 (Nat.card R : ℝ)⌋₊
  let gen : (Fin m → R) → Subgroup R := fun f ↦ Subgroup.closure (Set.range f)
  have hsurj : Function.Surjective gen := by
    intro H
    obtain ⟨S, hS_eq, hS_le⟩ := exists_finset_closure_eq_and_card_le_floor_logb H
    let e : Fin S.card ≃ S := S.equivFin.symm
    let f : Fin m → R := fun i ↦ if hi : (i : ℕ) < S.card then (e ⟨i, hi⟩ : R) else 1
    refine ⟨f, le_antisymm ?_ ?_⟩
    · refine (Subgroup.closure_le H).mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only [f]
      split_ifs with hi
      · exact hS_eq ▸ Subgroup.subset_closure (e ⟨i, hi⟩).2
      · exact H.one_mem
    · rw [← hS_eq]
      refine Subgroup.closure_mono fun x hx ↦ ?_
      let j : Fin S.card := e.symm ⟨x, hx⟩
      refine ⟨⟨j.1, j.2.trans_le hS_le⟩, ?_⟩
      dsimp only [f]
      simp only [j.2, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  calc Nat.card (Subgroup R)
      ≤ Nat.card (Fin m → R) := Nat.card_le_card_of_surjective gen hsurj
    _ = (Nat.card R) ^ m := by rw [Nat.card_fun, Nat.card_fin]

/-- Every finite group $R$ of order $r$ has at most $r^{\log_2 r}$ subgroups, i.e.,
$|\mathrm{Sub}(R)| \le |R|^{\log_2 |R|}$. -/
theorem natCard_subgroup_le_rpow_logb {R : Type*} [Group R] [Finite R] :
    (Nat.card (Subgroup R) : ℝ) ≤
      (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (Nat.card R : ℝ) := by exact_mod_cast (Nat.one_le_of_lt Nat.card_pos)
  have hlog_nn : 0 ≤ Real.logb 2 (Nat.card R : ℝ) := Real.logb_nonneg (by norm_num) hr1
  calc (Nat.card (Subgroup R) : ℝ)
      ≤ (((Nat.card R) ^ ⌊Real.logb 2 (Nat.card R : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast natCard_subgroup_le_pow_floor_logb
    _ = (Nat.card R : ℝ) ^ (⌊Real.logb 2 (Nat.card R : ℝ)⌋₊ : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (Nat.floor_le hlog_nn)

/-- For any prime $p$, integer $a \ge 1$, and positive multiple $r$ of $p^a$ with
$\gcd(p, r / p^a) = 1$, either $r \cdot S(p, a) \le p^{a \log_2(r) / 4}$ or $p \le 23$. -/
theorem mul_subgroupBoundS_le_or_le_23 {p a r : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hr : 0 < r)
    (hdvd : p ^ a ∣ r) (hcop : p.Coprime (r / p ^ a)) :
    (r : ℝ) * subgroupBoundS p a ≤ (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) ∨ p ≤ 23 := by
  rcases factor_le_or_small_prime hp ha hr hdvd hcop with
      hle | rfl | ⟨rfl, -⟩ | ⟨hp_mem, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl hle
  · right; decide
  · right; decide
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    omega
  all_goals right; decide

/-- For every natural number $p$ and every $a \le 5$, the sum of Gaussian $q$-binomial
coefficients equals the exact polynomial value of `subgroupBoundS`:
$\sum_{k=0}^a \binom{a}{k}_p = S(p, a)$. -/
theorem sum_natCast_qBinom_eq_subgroupBoundS_of_le_five (p : ℕ) {a : ℕ} (ha : a ≤ 5) :
    ∑ k ∈ Finset.range (a + 1), ((qBinom p a k : ℕ) : ℝ) = subgroupBoundS p a := by
  rw [← Nat.cast_sum]
  interval_cases a <;>
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, qBinom_zero_right,
        qBinom_self, qBinom_succ_succ, subgroupBoundS_zero, subgroupBoundS_one,
        subgroupBoundS_two, subgroupBoundS_three, subgroupBoundS_four, subgroupBoundS_five]
      push_cast
      ring

end Papers.arxiv_2210_02972
