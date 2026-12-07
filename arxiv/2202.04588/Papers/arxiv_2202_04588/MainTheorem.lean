module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrixExt
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies
public import Papers.arxiv_2202_04588.Cyclotomy

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Main Existence Theorem (`arXiv:2202.04588v2`, Section 8 and Theorem 1.4)

Formalizes Section 8 and Theorem 1.4 of Marco Buratti and Anamari Nakić,
*"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v2`) under standard Lean axioms,
including the additive SDF–DM composition lemma (`Lemma 8.1`), the general additive SDF
construction (`Theorem 8.2`), and the main existence and impossibility theorems for super-regular
and strictly additive Steiner `2`-designs (`Theorem 1.4`).

## Main declarations

- `lem_dieter_sdf_compose_dm`, `lem_dieter_exists_additiveSDF` (, `Lemma 8.1`):
  composition of an additive `(G, k, l)`-SDF with an additive `(H, k, μ)`-DM (`0 < μ`) yields an
  additive `(G × H, k, l * μ)`-SDF.
- `isZeroSumGroup_prod`, `isZeroSumGroup_galoisField_of_two_lt`: zero-sum closure under finite
  direct products and for finite fields of cardinality `> 2`.
- `thm_goodSDF` (, `Theorem 8.2`): for every `k ≥ 2` which is neither a prime
  power, nor singly even, nor of the form `2 ^ n * 3` (`n ≥ 2`), there exists an additive
  `(G, k, lam)`-SDF in a zero-sum group `G` of order `k` together with a prime `p ∣ k` such that
  `¬ p ∣ lam`.
- `thm_main_superRegular_infinite` (, `Theorem 1.4`): for every `k ≥ 3` that is not
  singly even and not of the form `2 ^ n * 3` (`n ≥ 2`), there exist infinitely many `v` with a
  super-regular `2-(v, k, 1)` design.
- `thm_main_superRegular_singlyEven_impossible`: no super-regular `2-(v, k, 1)` design exists for
  singly even `k ≥ 2`.
- `cor_main_strictlyAdditive_infinite`: corollary yielding infinitely many `v` with a strictly
  additive `2-(v, k, 1)` design under the same hypotheses on `k`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 1 (`L199-L206`):  and its strictly additive corollary.
  - Section 8 (`L1175-L1294`): , , and proof of .

## Formalization Notes

- In `Theorem 8.2` (, `main.tex` `L1204`), the paper claims `gcd(k, \lambda) = 1`
  for the constructed `(G, k, \lambda)`-SDF with `\lambda = (k - 1) r^k`. That coprimality claim
  fails whenever `r` and `k` share a prime factor (for instance at `k = 15`, where `q = 5`,
  `r = 3`, and `\lambda = 14 * 3^15` satisfies `gcd(15, \lambda) = 3 ≠ 1`). The construction does
  provide a prime `p ∣ k` with `¬ p ∣ \lambda` (the exact hypothesis required by `Lemma 7.4`),
  which is formalized here in `thm_goodSDF`.
-/

public section

namespace Papers.arxiv_2202_04588

section Section8MainTheorem

/-- **Lemma 8.1 (, composition form)**: Composing an additive
`(G, Fintype.card ι, l)`-strong difference family `S` with an additive `(H, ι, μ)`-difference
matrix `M` (`0 < μ`) via `S.sdfComposeDM M` yields an additive `(G × H, Fintype.card ι, l * μ)`-SDF.
-/
theorem lem_dieter_sdf_compose_dm {G H ι C : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsAdditiveSDF (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : M.IsAdditiveDiffMatrix μ) (hμ : 0 < μ) :
    (S.sdfComposeDM M).IsAdditiveSDF (Fintype.card ι) (l * μ) :=
  Multiset.isAdditiveSDF_sdfComposeDM hS hM hμ

/-- **Lemma 8.1 (, existential form)**: Given an additive `(G, k, lam)`-SDF `S`
and an additive `(H, k, μ)`-difference matrix `M` (`0 < μ`), there exists an additive
`(G × H, k, lam * μ)`-SDF. -/
theorem lem_dieter_exists_additiveSDF {G H C : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [Fintype C] {S : Multiset (Multiset G)} {k lam μ : ℕ}
    (hS : S.IsAdditiveSDF k lam) {M : Matrix (Fin k) C H}
    (hM : M.IsAdditiveDiffMatrix μ) (hμ : 0 < μ) :
    ∃ T : Multiset (Multiset (G × H)), T.IsAdditiveSDF k (lam * μ) := by
  refine ⟨S.sdfComposeDM M, ?_⟩
  have hS' : S.IsAdditiveSDF (Fintype.card (Fin k)) lam := by
    rwa [Fintype.card_fin]
  have hT := lem_dieter_sdf_compose_dm hS' hM hμ
  rwa [Fintype.card_fin] at hT

/-- The direct product `G × H` of two zero-sum finite abelian groups is zero-sum. -/
theorem isZeroSumGroup_prod {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (hG : IsZeroSumGroup G) (hH : IsZeroSumGroup H) :
    IsZeroSumGroup (G × H) := by
  rw [isZeroSumGroup_iff] at hG hH ⊢
  rw [Fintype.sum_prod_type]
  refine Prod.ext ?_ ?_
  · change (∑ x : G, ∑ y : H, (x, y)).1 = (0 : G)
    rw [Prod.fst_sum]
    simp_rw [Prod.fst_sum, Finset.sum_const, Finset.card_univ]
    rw [← Finset.smul_sum, hG, smul_zero]
  · change (∑ x : G, ∑ y : H, (x, y)).2 = (0 : H)
    rw [Prod.snd_sum]
    simp_rw [Prod.snd_sum, hH, Finset.sum_const_zero]

/-- Every finite field `F` of cardinality `2 < Fintype.card F` is zero-sum as an additive group. -/
theorem isZeroSumGroup_galoisField_of_two_lt {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) : IsZeroSumGroup F :=
  isZeroSumGroup_iff.mpr (FiniteField.sum_univ_eq_zero_of_two_lt_card hF)

private lemma exists_odd_prime_factor_pow_gt_three {k : ℕ} (hk : 2 ≤ k)
    (hnpow : ¬ IsPrimePow k) (hnsing : ¬ IsSinglyEven k)
    (hn23 : ¬ ∃ n, 2 ≤ n ∧ k = 2 ^ n * 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ≠ 2 ∧ 3 < ordProj[p] k := by
  have hk0 : k ≠ 0 := by omega
  by_cases hbig : ∃ p ∈ k.primeFactors, 5 ≤ p
  · rcases hbig with ⟨p, hp_mem, hp5⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have he : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hp hk0 hpk
    have hq_ge : p ≤ ordProj[p] k := Nat.le_self_pow (by omega) p
    exact ⟨p, hp, hpk, by omega, by omega⟩
  · push Not at hbig
    set a : ℕ := k.factorization 2
    set r2 : ℕ := ordCompl[2] k
    have hr2_eq : 2 ^ a * r2 = k := Nat.ordProj_mul_ordCompl_eq_self k 2
    have hn2r2 : ¬ 2 ∣ r2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hr2_ne0 : r2 ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr2_eq
      omega
    have hr2_ne1 : r2 ≠ 1 := by
      intro hr1
      rw [hr1, mul_one] at hr2_eq
      have ha_pos : a ≠ 0 := by
        intro ha0
        rw [ha0, pow_zero] at hr2_eq
        omega
      exact hnpow (hr2_eq ▸ Nat.prime_two.isPrimePow.pow ha_pos)
    set b : ℕ := r2.factorization 3
    set s : ℕ := ordCompl[3] r2
    have hs_eq : 3 ^ b * s = r2 := Nat.ordProj_mul_ordCompl_eq_self r2 3
    have hn3s : ¬ 3 ∣ s := Nat.not_dvd_ordCompl Nat.prime_three hr2_ne0
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      rw [hs0, mul_zero] at hs_eq
      exact hr2_ne0 hs_eq.symm
    have hs1 : s = 1 := by
      by_contra hs_ne1
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hs_ne1
      have hqr2 : q ∣ r2 := hq_dvd.trans ⟨3 ^ b, by rw [← hs_eq, mul_comm]⟩
      have hqk : q ∣ k := hqr2.trans ⟨2 ^ a, by rw [← hr2_eq, mul_comm]⟩
      have hq_lt : q < 5 := hbig q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqk, hk0⟩)
      have hq_ne2 : q ≠ 2 := fun h2 ↦ hn2r2 (h2 ▸ hqr2)
      have hq_ne3 : q ≠ 3 := fun h3 ↦ hn3s (h3 ▸ hq_dvd)
      have hq2 := hq_prime.two_le
      have hq_ne4 : q ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq_prime) (by decide)
      omega
    have hr2_pow : r2 = 3 ^ b := by rw [← hs_eq, hs1, mul_one]
    have hk_eq : k = 2 ^ a * 3 ^ b := by rw [← hr2_eq, hr2_pow]
    have hb_pos : b ≠ 0 := by
      intro hb0
      rw [hb0, pow_zero] at hr2_pow
      exact hr2_ne1 hr2_pow
    have ha_pos : a ≠ 0 := by
      intro ha0
      rw [ha0, pow_zero, one_mul] at hk_eq
      exact hnpow (hk_eq ▸ Nat.prime_three.isPrimePow.pow hb_pos)
    have ha2 : 2 ≤ a := by
      by_contra ha
      have ha1 : a = 1 := by omega
      have hodd3 : Odd (3 ^ b) := Odd.pow (by decide)
      rcases hodd3 with ⟨m, hm⟩
      have hmod4 : k % 4 = 2 := by
        rw [hk_eq, ha1, pow_one, hm]
        omega
      exact hnsing (isSinglyEven_iff.mpr hmod4)
    have hb2 : 2 ≤ b := by
      by_contra hb
      have hb1 : b = 1 := by omega
      exact hn23 ⟨a, ha2, by rw [hk_eq, hb1, pow_one]⟩
    have h3_dvd : 3 ^ b ∣ k := ⟨2 ^ a, by rw [hk_eq, mul_comm]⟩
    have h3_dvd_k : 3 ∣ k := (dvd_pow_self 3 hb_pos).trans h3_dvd
    have hb_le : b ≤ k.factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hk0).mp h3_dvd
    have hq_ge : 9 ≤ ordProj[3] k := by
      change 3 ^ 2 ≤ 3 ^ k.factorization 3
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨3, Nat.prime_three, h3_dvd_k, by decide, by omega⟩

/-- **Theorem 8.2 (, repaired prime-divisor condition)**: Let `k ≥ 2` be an
integer which is neither a prime power, nor singly even, nor of the form `2 ^ n * 3` (`n ≥ 2`).
Then there exist a zero-sum finite abelian group `G` of order `k`, an additive `(G, k, lam)`-SDF
`S`, and a prime `p ∣ k` with `¬ p ∣ lam`.

*Note on source statement*: `main.tex` `L1204` writes `gcd(k, lam) = 1` for the constructed
`lam = (k - 1) * r ^ k`, which fails when `k` and `r = k / q` share a prime factor (e.g. `k = 15`);
the construction gives a prime `p ∣ k` not dividing `lam`, matching `Lemma 7.4`. -/
theorem thm_goodSDF {k : ℕ} (hk : 2 ≤ k) (hnpow : ¬ IsPrimePow k) (hnsing : ¬ IsSinglyEven k)
    (hn23 : ¬ ∃ n, 2 ≤ n ∧ k = 2 ^ n * 3) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Multiset (Multiset G)) (lam p : ℕ),
      Fintype.card G = k ∧ IsZeroSumGroup G ∧ S.IsAdditiveSDF k lam ∧
        p.Prime ∧ p ∣ k ∧ ¬ p ∣ lam := by
  classical
  have hk0 : k ≠ 0 := by omega
  obtain ⟨p, hp, hpk, hp2, hq3⟩ := exists_odd_prime_factor_pow_gt_three hk hnpow hnsing hn23
  set e : ℕ := k.factorization p
  set q : ℕ := ordProj[p] k
  set r : ℕ := ordCompl[p] k
  have hqr : q * r = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hnpr : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hk0
  have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hk0 hpk
  have hq_eq : q = p ^ e := rfl
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hq_odd : Odd q := hq_eq ▸ hp_odd.pow
  have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hr3 : 3 ≤ r := by
    by_contra hr_lt
    have hr_lt' : r < 3 := Nat.lt_of_not_le hr_lt
    interval_cases r
    · rw [mul_zero] at hqr; omega
    · rw [mul_one] at hqr
      exact hnpow (hqr ▸ hq_eq ▸ hp.isPrimePow.pow he_pos.ne')
    · rcases hq_odd with ⟨m, hm⟩
      have hmod4 : k % 4 = 2 := by rw [← hqr, hm]; omega
      exact hnsing (isSinglyEven_iff.mpr hmod4)
  have hns_r : ¬ IsSinglyEven r := by
    intro hsing_r
    rw [isSinglyEven_iff] at hsing_r
    have hmod4 : k % 4 = 2 := by
      rw [← hqr, Nat.mul_mod, hsing_r]
      rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h1 | h3 <;> omega
    exact hnsing (isSinglyEven_iff.mpr hmod4)
  have hk12 : 12 ≤ k := hqr ▸ Nat.mul_le_mul hq3 hr3
  have _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he_pos.ne', hq_eq]
  have hF3 : 3 < Fintype.card F := hFcard ▸ hq3
  have hFodd : Fintype.card F % 2 = 1 := hFcard ▸ hq_mod2
  obtain ⟨H, _, _, hHcard, hHzs, _⟩ := exists_zeroSumGroup_of_not_isSinglyEven (by omega) hns_r
  let _ := Classical.decEq H
  have hFzs : IsZeroSumGroup F := isZeroSumGroup_galoisField_of_two_lt (by omega)
  have hprod_card : Fintype.card (F × H) = k := by rw [Fintype.card_prod, hFcard, hHcard, hqr]
  have hprod_zs : IsZeroSumGroup (F × H) := isZeroSumGroup_prod hFzs hHzs
  have hS1 := FiniteField.isAdditiveSDF_paleyReplicatedFamily hF3 hFodd (by omega : 1 ≤ r)
  rw [hFcard, hqr] at hS1
  have hM := Matrix.isAdditiveDiffMatrix_zeroSumTuplesDM (H := H) (k := k) (by omega)
  have hμ_pos : 0 < Fintype.card H ^ (k - 2) := pow_pos (by omega) _
  have hS := lem_dieter_sdf_compose_dm (ι := Fin k) (by rwa [Fintype.card_fin]) hM hμ_pos
  rw [Fintype.card_fin, hHcard] at hS
  have hlam_eq : (k - 1) * r ^ 2 * r ^ (k - 2) = (k - 1) * r ^ k := by
    rw [mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
  rw [hlam_eq] at hS
  refine ⟨F × H, inferInstance, inferInstance, _, (k - 1) * r ^ k, p,
    hprod_card, hprod_zs, hS, hp, hpk, ?_⟩
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · have h1' : p ∣ k - (k - 1) := Nat.dvd_sub hpk h1
    rw [Nat.sub_sub_self (by omega)] at h1'
    exact hp.not_dvd_one h1'
  · exact hnpr (hp.dvd_of_dvd_pow h2)

/-- **Theorem 1.4**: For every `k ≥ 3` that is neither singly even nor of the
form `2 ^ n * 3` (`n ≥ 2`), there exist infinitely many `v : ℕ` for which a super-regular Steiner
`2-(v, k, 1)` design exists. -/
theorem thm_main_superRegular_infinite {k : ℕ} (hk : 3 ≤ k) (hns : ¬ IsSinglyEven k)
    (hn23 : ¬ ∃ n, 2 ≤ n ∧ k = 2 ^ n * 3) :
    Set.Infinite {v : ℕ | ExistsSuperRegularSteinerDesign v k} := by
  by_cases hpow : IsPrimePow k
  · rw [isPrimePow_def] at hpow
    rcases hpow with ⟨p, e, hp, he, rfl⟩
    have _ : Fact p.Prime := ⟨hp.nat_prime⟩
    let F := GaloisField p e
    let _ : Fintype F := Fintype.ofFinite F
    have hFcard : Fintype.card F = p ^ e := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne']
    have hF2 : 2 < Fintype.card F := by omega
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hsr := existsSuperRegularSteinerDesign_affineLines F hF2 (by omega : 1 ≤ N + 1)
    rw [hFcard] at hsr
    have hlt : N < (p ^ e) ^ (N + 1) := by
      have h1 : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by decide))
      have h2 : 2 ^ (N + 1) ≤ (p ^ e) ^ (N + 1) := Nat.pow_le_pow_left (by omega) _
      exact h1.trans_le h2
    exact ⟨(p ^ e) ^ (N + 1), existsSuperRegularSteinerDesign_of_group hsr, hlt⟩
  · obtain ⟨G, _, _, S, lam, p, hGcard, hGzs, hS, hp, hpk, hplam⟩ :=
      thm_goodSDF (by omega) hpow hns hn23
    exact lem_crucial_infinitely_many_superRegular hGcard hGzs hS hp hpk hplam

/-- **Theorem 1.4 (, singly even impossibility)**: For every singly even `k`,
no super-regular Steiner `2-(v, k, 1)` design exists for any `v`. -/
theorem thm_main_superRegular_singlyEven_impossible {k : ℕ}
    (hsing : IsSinglyEven k) : ¬ ∃ v : ℕ, ExistsSuperRegularSteinerDesign v k := by
  rintro ⟨v, hv⟩
  rcases existsSuperRegularSteinerDesign_iff.mp hv with ⟨G, _, _, hunder⟩
  rcases (existsSuperRegularSteinerDesignUnder_iff G).mp hunder with ⟨ℬ, hst, hsup⟩
  exact (prop_superRegular_necessary hst hsup).2.2.2 hsing

/-- **Corollary to Theorem 1.4 (`main.tex` `L205-L206`)**: For every `k ≥ 3` that is neither singly
even nor of the form `2 ^ n * 3` (`n ≥ 2`), there exist infinitely many `v : ℕ` for which a
strictly additive Steiner `2-(v, k, 1)` design exists. -/
theorem cor_main_strictlyAdditive_infinite {k : ℕ} (hk : 3 ≤ k) (hns : ¬ IsSinglyEven k)
    (hn23 : ¬ ∃ n, 2 ≤ n ∧ k = 2 ^ n * 3) :
    Set.Infinite {v : ℕ | ExistsStrictlyAdditiveSteinerDesign v k} :=
  (thm_main_superRegular_infinite hk hns hn23).mono fun _ hv ↦
    ExistsSuperRegularSteinerDesign.existsStrictlyAdditiveSteinerDesign hv

end Section8MainTheorem

end Papers.arxiv_2202_04588
