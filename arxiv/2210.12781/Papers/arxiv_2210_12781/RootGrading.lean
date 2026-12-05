module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12781.CoordinateRing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Root Extraction in the `n`-Grading of `K[X_0, X_1]`

This module formalizes Lemma `\label{b4}` of Section 6 of Bakhyt Aitzhanova and Ualbai Umirbaev,
"Automorphisms of affine Veronese surfaces" (`arXiv:2210.12781`), under the sharper hypotheses
`1 ≤ n` and `(n : K) ≠ 0`, together with explicit hypothesis-sharpness counterexamples.

## Main declarations

- `Papers.«arxiv-2210.12781».mem_nGradedPiece_of_pow_mem_zero`: Lemma `\label{b4}` of the
  paper (generalized from the paper's standing `2 ≤ n` and characteristic-zero assumptions to
  `1 ≤ n` and `(n : K) ≠ 0`): if `p ^ n ∈ K[x, y]_0` in `K[X_0, X_1]`, then
  `p ∈ nGradedPiece n K i` for some `i : ZMod n`.
- `Papers.«arxiv-2210.12781».counterexample_pow_mem_zero_charTwo` and
  `Papers.«arxiv-2210.12781».counterexample_pow_mem_zero_degZero`: sharpness counterexamples
  showing that neither `(n : K) ≠ 0` nor `1 ≤ n` can be dropped from the generalized statement.

## Source correspondence

- Section 6, Lemma 4 (`main.tex:534`): `mem_nGradedPiece_of_pow_mem_zero`
  (assuming `1 ≤ n` and `(n : K) ≠ 0`, both satisfied under the paper's standing hypotheses
  `2 ≤ n` and `char K = 0`).

## Formalization notes

Under the paper's standing assumptions `2 ≤ n` from Section 1 and `char K = 0` from Section 4,
both `1 ≤ n` and `(n : K) ≠ 0` hold; the sharpness counterexamples verify that the proof's
divisibility by `n` cannot be extended to `p ∣ n` or `n = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

section RootGrading

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma nGradedPiece_pow_self {n : ℕ} {K : Type*} [Field K] {i : ZMod n}
    {q : MvPolynomial (Fin 2) K} (hq : q ∈ nGradedPiece n K i) :
    ∀ k : ℕ, q ^ k ∈ nGradedPiece n K ((k : ZMod n) * i)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact nGradedPiece_mul n K ((k : ZMod n) * i) i (nGradedPiece_pow_self hq k) hq

private lemma coeff_pow_eq_coeff_homogeneousComponent_pow {K : Type*} [Field K]
    (q : MvPolynomial (Fin 2) K) {i₁ : ℕ} (hq_min : ∀ d ∈ q.support, i₁ ≤ d.degree)
    (k : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = k * i₁) :
    (q ^ k).coeff d = ((homogeneousComponent i₁ q) ^ k).coeff d := by
  classical
  have hpow_min : ∀ m : ℕ, ∀ e ∈ (q ^ m).support, m * i₁ ≤ e.degree := by
    intro m
    induction m with
    | zero => intro e _; simp
    | succ m ih =>
      intro e he
      rw [pow_succ] at he
      rcases Finset.mem_add.mp (support_mul (q ^ m) q he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
      rw [map_add, Nat.succ_mul]
      exact add_le_add (ih e₁ he₁) (hq_min e₂ he₂)
  induction k generalizing d with
  | zero =>
    have hd0 : d = 0 := by
      ext i
      have h0 : d i ≤ d.degree := by
        rw [Finsupp.degree_apply]
        by_cases hi : i ∈ d.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      have hd_deg : d.degree = 0 := by simp [hd]
      have hdi : d i = 0 := by omega
      simp [hdi]
    subst hd0; simp
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_sum : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    have hdeg_sum : xy.1.degree + xy.2.degree = k * i₁ + i₁ := by
      have := congr_arg Finsupp.degree hxy_sum
      rw [map_add] at this
      rw [this, hd, Nat.succ_mul]
    by_cases h1 : (q ^ k).coeff xy.1 = 0
    · have h1' : (homogeneousComponent i₁ q ^ k).coeff xy.1 = 0 := by
        by_cases hdeg1 : xy.1.degree = k * i₁
        · rwa [← ih xy.1 hdeg1]
        · refine notMem_support_iff.mp fun hmem ↦ hdeg1 ?_
          have hhom : (homogeneousComponent i₁ q ^ k).IsHomogeneous (k * i₁) := by
            simpa [Nat.mul_comm] using (homogeneousComponent_isHomogeneous i₁ q).pow k
          exact hhom.degree_eq_sum_deg_support hmem ▸ Finsupp.degree_apply xy.1
      rw [h1, h1', zero_mul, zero_mul]
    · have hxy1_ge : k * i₁ ≤ xy.1.degree := hpow_min k xy.1 (mem_support_iff.mpr h1)
      by_cases h2 : q.coeff xy.2 = 0
      · have h2' : (homogeneousComponent i₁ q).coeff xy.2 = 0 := by
          rw [coeff_homogeneousComponent]; split_ifs <;> [exact h2; rfl]
        rw [h2, h2', mul_zero, mul_zero]
      · have hxy2_ge : i₁ ≤ xy.2.degree := hq_min xy.2 (mem_support_iff.mpr h2)
        have hxy1_eq : xy.1.degree = k * i₁ := by omega
        have hxy2_eq : xy.2.degree = i₁ := by omega
        rw [ih xy.1 hxy1_eq, coeff_homogeneousComponent, ite_eq_left hxy2_eq]

private lemma homogeneousComponent_add_pow_split {K : Type*} [Field K]
    (q r : MvPolynomial (Fin 2) K) {i₁ s : ℕ} (hs : i₁ < s) (n : ℕ) (hn : 1 ≤ n)
    (hq_min : ∀ d ∈ q.support, i₁ ≤ d.degree)
    (hr_min : ∀ d ∈ r.support, s ≤ d.degree) :
    homogeneousComponent ((n - 1) * i₁ + s) ((q + r) ^ n) =
      homogeneousComponent ((n - 1) * i₁ + s) (q ^ n) +
        (n : K) • (homogeneousComponent i₁ q ^ (n - 1) * homogeneousComponent s r) := by
  classical
  have hpow_q : ∀ k : ℕ, ∀ d ∈ (q ^ k).support, k * i₁ ≤ d.degree := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      rw [pow_succ] at hd
      rcases Finset.mem_add.mp (support_mul (q ^ k) q hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [map_add, Nat.succ_mul]
      exact add_le_add (ih d₁ hd₁) (hq_min d₂ hd₂)
  have hpow_r : ∀ k : ℕ, 1 ≤ k → ∀ d ∈ (r ^ k).support, k * s ≤ d.degree := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro d hd
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [zero_add, pow_one] at hd; simpa using hr_min d hd
      · rw [pow_succ] at hd
        rcases Finset.mem_add.mp (support_mul (r ^ k) r hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [map_add, Nat.succ_mul]
        exact add_le_add (ih (Nat.one_le_iff_ne_zero.mpr hk0) d₁ hd₁) (hr_min d₂ hd₂)
  rw [add_comm q r, add_pow, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm]
  congr 1
  have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hterm_eq : ∀ k : ℕ,
      r ^ (k + 1) * q ^ (n - (k + 1)) * (n.choose (k + 1) : MvPolynomial (Fin 2) K) =
        r ^ (k + 1) * q ^ (n - (k + 1)) * C (n.choose (k + 1) : K) := fun _ ↦ rfl
  simp_rw [hterm_eq]
  have hsum_single :
      ∑ k ∈ Finset.range n,
        homogeneousComponent ((n - 1) * i₁ + s)
          (r ^ (k + 1) * q ^ (n - (k + 1)) * C (n.choose (k + 1) : K)) =
      homogeneousComponent ((n - 1) * i₁ + s)
        (r ^ 1 * q ^ (n - 1) * C (n.choose 1 : K)) := by
    refine Finset.sum_eq_single_of_mem 0 h0_mem fun k hk hk0 ↦ ?_
    have hk_le : k + 1 ≤ n := Finset.mem_range.mp hk
    refine homogeneousComponent_eq_zero' _ _ fun d hd ↦ ?_
    rcases Finset.mem_add.mp (support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rcases Finset.mem_add.mp (support_mul _ _ hd₁) with ⟨da, hda, db, hdb, rfl⟩
    have hdc : d₂ = 0 := by
      rw [C_apply, support_monomial] at hd₂
      split_ifs at hd₂
      · simp at hd₂
      · exact Finset.mem_singleton.mp hd₂
    subst hdc
    simp only [add_zero, map_add]
    have hda_ge : (k + 1) * s ≤ da.degree := hpow_r (k + 1) (by omega) da hda
    have hdb_ge : (n - (k + 1)) * i₁ ≤ db.degree := hpow_q (n - (k + 1)) db hdb
    have hk1_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hdiff_s : s < (k + 1) * s := by
      have : (k : ℤ) ≥ 1 := by omega
      have : (i₁ : ℤ) < (s : ℤ) := by exact_mod_cast hs
      zify; nlinarith
    have hlt : (n - 1) * i₁ + s < (k + 1) * s + (n - (k + 1)) * i₁ := by
      have : ((k : ℤ) * ((s : ℤ) - (i₁ : ℤ))) ≥ 1 := by
        have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk1_pos
        have h2 : (1 : ℤ) ≤ (s : ℤ) - (i₁ : ℤ) := by omega
        nlinarith
      zify [hn, hk_le]
      linarith
    omega
  rw [hsum_single]
  have hterm1 :
      r ^ 1 * q ^ (n - 1) * C (n.choose 1 : K) = (n : K) • (q ^ (n - 1) * r) := by
    rw [pow_one, Nat.choose_one_right, smul_eq_C_mul]
    ring
  rw [hterm1, smul_eq_C_mul, homogeneousComponent_C_mul, ← smul_eq_C_mul]
  congr 1
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd_eq
  · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_sum : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    have hdeg_sum : xy.1.degree + xy.2.degree = (n - 1) * i₁ + s := by
      rw [← map_add, hxy_sum, hd_eq]
    by_cases h1 : (q ^ (n - 1)).coeff xy.1 = 0
    · have h1' : (homogeneousComponent i₁ q ^ (n - 1)).coeff xy.1 = 0 := by
        by_cases hdeg1 : xy.1.degree = (n - 1) * i₁
        · rwa [← coeff_pow_eq_coeff_homogeneousComponent_pow q hq_min (n - 1) xy.1 hdeg1]
        · refine notMem_support_iff.mp fun hmem ↦ hdeg1 ?_
          have hhom : (homogeneousComponent i₁ q ^ (n - 1)).IsHomogeneous ((n - 1) * i₁) := by
            simpa [Nat.mul_comm] using (homogeneousComponent_isHomogeneous i₁ q).pow (n - 1)
          exact hhom.degree_eq_sum_deg_support hmem ▸ Finsupp.degree_apply xy.1
      rw [h1, h1', zero_mul, zero_mul]
    · have hxy1_ge : (n - 1) * i₁ ≤ xy.1.degree := hpow_q (n - 1) xy.1 (mem_support_iff.mpr h1)
      by_cases h2 : r.coeff xy.2 = 0
      · have h2' : (homogeneousComponent s r).coeff xy.2 = 0 := by
          rw [coeff_homogeneousComponent]; split_ifs <;> [exact h2; rfl]
        rw [h2, h2', mul_zero, mul_zero]
      · have hxy2_ge : s ≤ xy.2.degree := hr_min xy.2 (mem_support_iff.mpr h2)
        have hxy1_eq : xy.1.degree = (n - 1) * i₁ := by omega
        have hxy2_eq : xy.2.degree = s := by omega
        rw [coeff_pow_eq_coeff_homogeneousComponent_pow q hq_min (n - 1) xy.1 hxy1_eq,
          coeff_homogeneousComponent, ite_eq_left hxy2_eq]
  · symm
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hxy_sum : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : (homogeneousComponent i₁ q ^ (n - 1)).coeff xy.1 = 0
    · rw [h1, zero_mul]
    · have hhom : (homogeneousComponent i₁ q ^ (n - 1)).IsHomogeneous ((n - 1) * i₁) := by
        simpa [Nat.mul_comm] using (homogeneousComponent_isHomogeneous i₁ q).pow (n - 1)
      have hxy1_deg : xy.1.degree = (n - 1) * i₁ := by
        have hs1 := hhom.degree_eq_sum_deg_support (mem_support_iff.mpr h1)
        rw [← Finsupp.degree_apply xy.1] at hs1
        exact hs1.symm
      rw [coeff_homogeneousComponent]
      split_ifs with hxy2_deg
      · exfalso
        apply hd_eq
        rw [← hxy_sum, map_add, hxy1_deg, hxy2_deg]
      · simp

/-- **Lemma `b4`** (`main.tex:534`, generalized to `1 ≤ n` and `(n : K) ≠ 0`):
if `p ^ n ∈ nGradedPiece n K 0` in `K[X_0, X_1]`, where `1 ≤ n` and `(n : K) ≠ 0`, then
`p ∈ nGradedPiece n K i` for some `i : ZMod n`. -/
theorem mem_nGradedPiece_of_pow_mem_zero {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] (hnK : (n : K) ≠ 0) {p : MvPolynomial (Fin 2) K}
    (hp : p ^ n ∈ nGradedPiece n K 0) :
    ∃ i : ZMod n, p ∈ nGradedPiece n K i := by
  classical
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨0, (nGradedPiece n K 0).zero_mem⟩
  have hps : p.support.Nonempty := support_nonempty.mpr hp0
  obtain ⟨d₁, hd₁, hd₁_min⟩ := Finset.exists_min_image p.support Finsupp.degree hps
  let i : ZMod n := (d₁.degree : ZMod n)
  refine ⟨i, ?_⟩
  rw [mem_nGradedPiece_iff]
  by_contra! hbad
  let bad : Finset (Fin 2 →₀ ℕ) := p.support.filter (fun d ↦ (d.degree : ZMod n) ≠ i)
  have hbad_ne : bad.Nonempty := by
    obtain ⟨d, hd, hdi⟩ := hbad
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdi⟩⟩
  obtain ⟨ds, hds_mem, hds_min⟩ := Finset.exists_min_image bad Finsupp.degree hbad_ne
  have hds_supp : ds ∈ p.support := (Finset.mem_filter.mp hds_mem).1
  have hds_ne : (ds.degree : ZMod n) ≠ i := (Finset.mem_filter.mp hds_mem).2
  set s : ℕ := ds.degree
  set i₁ : ℕ := d₁.degree
  have hi₁_le_s : i₁ ≤ s := hd₁_min ds hds_supp
  have hi₁_lt_s : i₁ < s := lt_of_le_of_ne hi₁_le_s fun heq ↦ hds_ne (by simp [i, i₁, s, heq])
  let good : Finset (Fin 2 →₀ ℕ) :=
    p.support.filter (fun d ↦ (d.degree : ZMod n) = i ∧ d.degree < s)
  let q : MvPolynomial (Fin 2) K := ∑ d ∈ good, monomial d (p.coeff d)
  let r : MvPolynomial (Fin 2) K := p - q
  have hcoeff_q : ∀ d : Fin 2 →₀ ℕ, q.coeff d = if d ∈ good then p.coeff d else 0 := by
    intro d
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [hed]
      · intro hnot; exact absurd hd hnot
    · refine Finset.sum_eq_zero fun e he ↦ ?_
      have hed : e ≠ d := fun h ↦ hd (h ▸ he)
      simp [hed]
  have hq_supp : ∀ d ∈ q.support, d ∈ good := fun d hd ↦ by
    rw [mem_support_iff, hcoeff_q] at hd
    by_contra hnot; simp [hnot] at hd
  have hq_mem : q ∈ nGradedPiece n K i := fun d hd ↦ (Finset.mem_filter.mp (hq_supp d hd)).2.1
  have hqn_mem : q ^ n ∈ nGradedPiece n K 0 := by
    have hpow := nGradedPiece_pow_self hq_mem n
    have hn0 : (n : ZMod n) * i = 0 := by simp
    rwa [hn0] at hpow
  have hq_min : ∀ d ∈ q.support, i₁ ≤ d.degree := fun d hd ↦
    hd₁_min d (Finset.mem_filter.mp (hq_supp d hd)).1
  have hr_min : ∀ d ∈ r.support, s ≤ d.degree := fun d hd ↦ by
    have hdp : d ∈ p.support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff_q] at hd
      split_ifs at hd
      · simp at hd
      · rwa [sub_zero, ← mem_support_iff] at hd
    have hnot_good : d ∉ good := fun hg ↦ by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff_q,
        ite_eq_left hg, sub_self] at hd
      exact hd rfl
    by_contra hlt
    push Not at hlt
    have hdbad : d ∈ bad := by
      rw [Finset.mem_filter]
      refine ⟨hdp, fun hdeg ↦ hnot_good (Finset.mem_filter.mpr ⟨hdp, hdeg, hlt⟩)⟩
    have := hds_min d hdbad
    omega
  set t : ℕ := (n - 1) * i₁ + s
  have ht_mod : (t : ZMod n) ≠ 0 := by
    have hti : (t : ZMod n) = s - i := by
      have hi_eq : (i₁ : ZMod n) = i := rfl
      have hmul : ((n - 1 : ℕ) : ZMod n) * (i₁ : ZMod n) = -i := by
        calc
          ((n - 1 : ℕ) : ZMod n) * (i₁ : ZMod n) = ((n : ZMod n) - 1) * i := by
            rw [← hi_eq, Nat.cast_sub hn, Nat.cast_one]
          _ = -i := by simp
      simp only [t, Nat.cast_add, Nat.cast_mul, hmul]
      ring
    rw [hti, sub_ne_zero]
    exact hds_ne
  have hhom_pn : homogeneousComponent t (p ^ n) = 0 := by
    refine homogeneousComponent_eq_zero' t (p ^ n) fun d hd ↦ ?_
    have h0 := hp d hd
    intro hdt
    apply ht_mod
    rw [← hdt, h0]
  have hhom_qn : homogeneousComponent t (q ^ n) = 0 := by
    refine homogeneousComponent_eq_zero' t (q ^ n) fun d hd ↦ ?_
    have h0 := hqn_mem d hd
    intro hdt
    apply ht_mod
    rw [← hdt, h0]
  have hp_eq : p = q + r := by ring
  have hsplit := homogeneousComponent_add_pow_split q r hi₁_lt_s n hn hq_min hr_min
  rw [← hp_eq, hhom_pn, hhom_qn, zero_add] at hsplit
  have hprod0 : homogeneousComponent i₁ q ^ (n - 1) * homogeneousComponent s r = 0 := by
    have hsm := congr_arg ((n : K)⁻¹ • ·) hsplit.symm
    simpa [smul_smul, inv_mul_cancel₀ hnK] using hsm
  have hq0_ne : homogeneousComponent i₁ q ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff d₁) h0
    rw [coeff_homogeneousComponent, ite_eq_left (rfl : d₁.degree = i₁),
      hcoeff_q, ite_eq_left (Finset.mem_filter.mpr ⟨hd₁, rfl, hi₁_lt_s⟩),
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (mem_support_iff.mp hd₁) hc
  have hrs_ne : homogeneousComponent s r ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff ds) h0
    have hds_not_good : ds ∉ good := fun hg ↦ hds_ne (Finset.mem_filter.mp hg).2.1
    rw [coeff_homogeneousComponent, ite_eq_left (rfl : ds.degree = s),
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff_q, ite_eq_right hds_not_good, sub_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (mem_support_iff.mp hds_supp) hc
  rcases mul_eq_zero.mp hprod0 with hpow0 | hr0
  · exact hq0_ne (eq_zero_of_pow_eq_zero hpow0)
  · exact hrs_ne hr0

/-- Sharpness check showing `(n : K) ≠ 0` is essential in `mem_nGradedPiece_of_pow_mem_zero`:
over any field `K` of characteristic `2` with `n = 2`,
`(1 + X_0)^2 = 1 + X_0^2 ∈ nGradedPiece 2 K 0`, whereas `1 + X_0 ∉ nGradedPiece 2 K i`
for every `i : ZMod 2`. -/
theorem counterexample_pow_mem_zero_charTwo (K : Type*) [Field K] [CharP K 2] :
    let p : MvPolynomial (Fin 2) K := 1 + X 0
    p ^ 2 ∈ nGradedPiece 2 K 0 ∧ ∀ i : ZMod 2, p ∉ nGradedPiece 2 K i := by
  intro p
  have hp_sq : p ^ 2 = 1 + X (0 : Fin 2) ^ 2 := by
    dsimp [p]
    rw [add_pow_two]
    have h2 : (2 : MvPolynomial (Fin 2) K) * 1 * X 0 = 0 := by
      have hchar : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
      rw [show (2 : MvPolynomial (Fin 2) K) = C (2 : K) from rfl, hchar, map_zero,
        zero_mul, zero_mul]
    rw [one_pow, h2, add_zero]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hp_sq]
    refine (nGradedPiece 2 K 0).add_mem (one_mem_nGradedPiece_zero 2 K) ?_
    rw [sq]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hm := nGradedPiece_mul 2 K 1 1 (X_zero_mem_nGradedPiece_one 2 K)
      (X_zero_mem_nGradedPiece_one 2 K)
    rwa [h11] at hm
  · have hc0 : p.coeff (0 : Fin 2 →₀ ℕ) = 1 := by
      change ((1 : MvPolynomial (Fin 2) K) + X 0).coeff 0 = 1
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, ite_eq_left rfl, coeff_X,
        ite_eq_right (by intro h; have := DFunLike.congr_fun h 0; simp at this), add_zero]
    have hcX : p.coeff (Finsupp.single 0 1) = 1 := by
      change ((1 : MvPolynomial (Fin 2) K) + X 0).coeff (Finsupp.single 0 1) = 1
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one,
        ite_eq_right (by intro h; have := DFunLike.congr_fun h 0; simp at this),
        coeff_X, ite_eq_left rfl, zero_add]
    have h0 := hi 0 (mem_support_iff.mpr (by rw [hc0]; exact one_ne_zero))
    have h1 := hi (Finsupp.single 0 1) (mem_support_iff.mpr (by rw [hcX]; exact one_ne_zero))
    rw [map_zero] at h0
    rw [Finsupp.degree_single, Nat.cast_one] at h1
    have h01 : (0 : ZMod 2) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)

/-- Sharpness check showing `1 ≤ n` is essential in `mem_nGradedPiece_of_pow_mem_zero`: for `n = 0`,
`(1 + X_0)^0 = 1 ∈ nGradedPiece 0 ℚ 0`, whereas `1 + X_0 ∉ nGradedPiece 0 ℚ i` for every
`i : ZMod 0`. -/
theorem counterexample_pow_mem_zero_degZero :
    let p : MvPolynomial (Fin 2) ℚ := 1 + X 0
    p ^ 0 ∈ nGradedPiece 0 ℚ 0 ∧ ∀ i : ZMod 0, p ∉ nGradedPiece 0 ℚ i := by
  intro p
  refine ⟨by rw [pow_zero]; exact one_mem_nGradedPiece_zero 0 ℚ, fun i hi ↦ ?_⟩
  have hc0 : p.coeff (0 : Fin 2 →₀ ℕ) = 1 := by
    change ((1 : MvPolynomial (Fin 2) ℚ) + X 0).coeff 0 = 1
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, ite_eq_left rfl, coeff_X,
      ite_eq_right (by intro h; have := DFunLike.congr_fun h 0; simp at this), add_zero]
  have hcX : p.coeff (Finsupp.single 0 1) = 1 := by
    change ((1 : MvPolynomial (Fin 2) ℚ) + X 0).coeff (Finsupp.single 0 1) = 1
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one,
      ite_eq_right (by intro h; have := DFunLike.congr_fun h 0; simp at this),
      coeff_X, ite_eq_left rfl, zero_add]
  have h0 := hi 0 (mem_support_iff.mpr (by rw [hc0]; norm_num))
  have h1 := hi (Finsupp.single 0 1) (mem_support_iff.mpr (by rw [hcX]; norm_num))
  rw [map_zero] at h0
  rw [Finsupp.degree_single, Nat.cast_one] at h1
  have h01 : (0 : ZMod 0) = 1 := h0.trans h1.symm
  exact absurd h01 (by decide)

end RootGrading

end Papers.arxiv_2210_12781
