module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.BasicInequalities
public import Papers.arxiv_2203_12704.SemidirectOrbits

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Abelian Complements in Semidirect Products (Section 3)

This module formalizes Lemmas 3.1 and 3.2 of Elsharif and Lewis (`arXiv:2203.12704` v1),
together with the explicit counterexample for the omitted exception $|H| = 121$ in Lemma 3.2
when $p = 3$ and $V \cong \mathbb{F}_{3^5}$.

## Main declarations

* `Papers.arxiv_2203_12704.abelian_complement_acdSubfield_ge`: Lemma 3.1 of `arXiv:2203.12704`.
* `Papers.arxiv_2203_12704.abelian_complement_p3_acdSubfield_ge`: Lemma 3.2 of `arXiv:2203.12704`
  (repaired to exclude both $A^k(H) = 1 \wedge |H| = 13$ and $A^k(H) = 1 \wedge |H| = 121$).
* `Papers.arxiv_2203_12704.erratum_lem3_2_counterexample_C121`: explicit counterexample on
  $G = \mathbb{F}_{3^5} \rtimes C_{121}$ showing $\mathrm{acd}_{\mathbb{C}}(G) = 121 / 41 <
  182 / 61$.

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lem3.1}`, lines 188–246): `abelian_complement_acdSubfield_ge`.
* Section 3, Lemma 3.2 (`\label{lem3.2}`, lines 256–285):
  `abelian_complement_p3_acdSubfield_ge`, `erratum_lem3_2_counterexample_C121`.

## Formalization notes

* Lemma 3.2 (line 258 of `arXiv:2203.12704` v1) states that $\mathrm{acd}_k(G) \ge 182 / 61$
  except when $A^k(H) = 1$ and $|H| = 13$. For $V = \mathbb{F}_{3^5}$ ($|V| = 243$) and
  $H = C_{121} \le \mathbb{F}_{3^5}^\times$ ($3^5 - 1 = 2 \cdot 121$), $G = V \rtimes H$ has odd
  order $29403$ and $\mathrm{acd}_k(G) = 121 / 41 < 182 / 61$ whenever $k$ contains $121$st roots
  of unity (e.g. $k = \mathbb{C}$). See `erratum_lem3_2_counterexample_C121`.
-/

public section

namespace Papers.arxiv_2203_12704

/-! ### Section 3: Abelian complements (Lemmas 3.1 and 3.2) -/

section AbelianComplement

private lemma frobeniusSubfieldAvg_eq_frobeniusDegAvg (h l q : ℕ) :
    frobeniusSubfieldAvg h l q = frobeniusDegAvg (q : ℝ) (l : ℝ) (h : ℝ) := by
  rw [frobeniusSubfieldAvg_def, frobeniusDegAvg_apply]
  ring

private lemma subgroup_eq_bot_of_index_eq_card {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (h : K.index = Nat.card G) : K = ⊥ := by
  have hmul := Subgroup.card_mul_index K
  rw [h] at hmul
  have hK1 : Nat.card K = 1 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans (one_mul _).symm)
  have hsub : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hK1)
  rw [eq_bot_iff]
  intro x hx
  exact congrArg Subtype.val (@Subsingleton.elim K hsub ⟨x, hx⟩ 1)

private lemma frobenius_abelian_params {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    [Nontrivial H] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) :
    ∃ a : ℕ, 1 ≤ a ∧ Nat.card V = p ^ a ∧ Odd p ∧ Odd (Nat.card H) ∧
      3 ≤ Nat.card H ∧ 2 * Nat.card H ∣ p ^ a - 1 ∧
      Nat.card H ≤ (p ^ a - 1) / 2 ∧ 7 ≤ p ^ a ∧
      (charKernelSubfield k H).index = Nat.gcd (Nat.card H) (rootOrderLcm k (Nat.card H)) ∧
      acdSubfield k G = frobeniusDegAvg ((p : ℝ) ^ a) ((charKernelSubfield k H).index : ℝ)
        (Nat.card H : ℝ) := by
  have hoddH : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hoddV : Odd (Nat.card V) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card V)
  have hH_gt1 : 1 < Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hH_ge3 : 3 ≤ Nat.card H := by
    obtain ⟨m, hm⟩ := hoddH
    omega
  obtain ⟨a, ha_pos, ha_card⟩ := card_eq_prime_pow_of_isElemAbelianPGroup hp V hV
  have hp_odd : Odd p := by
    have hdvd : p ∣ Nat.card V := ha_card ▸ dvd_pow_self p (by omega)
    exact hoddV.of_dvd_nat hdvd
  obtain ⟨hH_dvd, _, _, _, hacd_eq⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV hfaith hirr k hk
  rw [ha_card] at hH_dvd
  have hpow_ge3 : 3 ≤ p ^ a := by
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      obtain ⟨m, hm⟩ := hp_odd
      omega
    calc
      3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
  have heven_sub1 : 2 ∣ p ^ a - 1 := by
    have hodd_pow : Odd (p ^ a) := ha_card ▸ hoddV
    obtain ⟨m, hm⟩ := hodd_pow
    exact ⟨m, by omega⟩
  have h2H_dvd : 2 * Nat.card H ∣ p ^ a - 1 :=
    (Nat.coprime_two_left.mpr hoddH).mul_dvd_of_dvd_of_dvd heven_sub1 hH_dvd
  have h2H_le : 2 * Nat.card H ≤ p ^ a - 1 := Nat.le_of_dvd (by omega) h2H_dvd
  have hH_le_half : Nat.card H ≤ (p ^ a - 1) / 2 := by omega
  have hpa_ge7 : 7 ≤ p ^ a := by omega
  have : Nontrivial V := hV.1
  have : IsMulCommutative V := hV.2.1
  have hcyc : IsCyclic H := isCyclic_of_isMulCommutative_faithful_irred V H hfaith hirr
  have hl_gcd :
      (charKernelSubfield k H).index = Nat.gcd (Nat.card H) (rootOrderLcm k (Nat.card H)) :=
    (index_charKernelSubfield_eq_gcd_of_isCyclic k).trans (Nat.gcd_comm _ _)
  refine ⟨a, ha_pos, ha_card, hp_odd, hoddH, hH_ge3, h2H_dvd, hH_le_half, hpa_ge7, hl_gcd, ?_⟩
  rw [hacd_eq, ha_card, frobeniusSubfieldAvg_eq_frobeniusDegAvg, Nat.cast_pow]

/-- **Lemma 3.1** of Elsharif–Lewis (`arXiv:2203.12704` v1):
When $G = HV$ has odd order with $V$ an elementary abelian $p$-group and $H$ a nontrivial abelian
group acting faithfully and irreducibly on $V$, $k \le \mathbb{C}$ contains a primitive $p$-th
root of unity, and $t$ is the least common multiple of the orders of roots of unity in $k$
dividing $|H|$:
1. If $p \equiv 1 \pmod 3$ and $3 \mid t$, then $\mathrm{acd}_k(G) \ge 3(p+2)/(p+8)$.
2. If $p \equiv 2 \pmod 3$, $(p-1)/2 \nmid t$, and $3 \mid t$, then
   $\mathrm{acd}_k(G) \ge 3(p^2+2)/(p^2+8)$.
3. If $p \equiv 2 \pmod 3$ and $(p-1)/2 \mid t$, then
   $\mathrm{acd}_k(G) \ge 3(p-1)/(p+3)$.
4. If $p \equiv 1 \pmod 3$ and $3 \nmid t$, then $\mathrm{acd}_k(G) \ge 3p/(p+2)$.
5. If $p \equiv 2 \pmod 3$, $(p-1)/2 \nmid t$, and $3 \nmid t$, then
   $\mathrm{acd}_k(G) \ge 3p^2/(p^2+2)$. -/
theorem abelian_complement_acdSubfield_ge {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    [Nontrivial H] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) :
    let t := rootOrderLcm k (Nat.card H)
    (p % 3 = 1 → 3 ∣ t → 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8) ≤ acdSubfield k G) ∧
      (p % 3 = 2 → ¬ ((p - 1) / 2 ∣ t) → 3 ∣ t →
        3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) ≤ acdSubfield k G) ∧
      (p % 3 = 2 → (p - 1) / 2 ∣ t →
        3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) ≤ acdSubfield k G) ∧
      (p % 3 = 1 → ¬ 3 ∣ t → 3 * (p : ℝ) / ((p : ℝ) + 2) ≤ acdSubfield k G) ∧
      (p % 3 = 2 → ¬ ((p - 1) / 2 ∣ t) → ¬ 3 ∣ t →
        3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) ≤ acdSubfield k G) := by
  dsimp only
  obtain ⟨a, ha_pos, ha_card, hp_odd, hoddH, hH_ge3, h2H_dvd, hH_le_half, hpa_ge7, hl_gcd, hacd⟩ :=
    frobenius_abelian_params hodd V H hVH hp hV hfaith hirr k hk
  set t := rootOrderLcm k (Nat.card H)
  set l := (charKernelSubfield k H).index
  have hl_pos : 1 ≤ l := Subgroup.index_pos
  have hl_dvd_H : l ∣ Nat.card H := hl_gcd ▸ Nat.gcd_dvd_left _ _
  have hl_dvd_t : l ∣ t := hl_gcd ▸ Nat.gcd_dvd_right _ _
  have hl_le_H : l ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos hl_dvd_H
  have hl_odd : Odd l := hoddH.of_dvd_nat hl_dvd_H
  have h2l_dvd : 2 * l ∣ p ^ a - 1 := dvd_trans (Nat.mul_dvd_mul_left 2 hl_dvd_H) h2H_dvd
  have hq_gt1 : (1 : ℝ) < (p : ℝ) ^ a := by exact_mod_cast (by omega : 1 < p ^ a)
  have hl_ge1_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
  have hl_le_H_real : (l : ℝ) ≤ (Nat.card H : ℝ) := by exact_mod_cast hl_le_H
  have hH_le_half_real : (Nat.card H : ℝ) ≤ (((p : ℝ) ^ a - 1) / 2) := by
    rw [le_div_iff₀ (by norm_num)]
    have h2 : (2 * Nat.card H : ℕ) ≤ p ^ a - 1 := Nat.le_of_dvd (by omega) h2H_dvd
    have h2' : (2 : ℝ) * (Nat.card H : ℝ) ≤ ((p ^ a - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h2'
    linarith
  have hl_le_half_real : (l : ℝ) ≤ (((p : ℝ) ^ a - 1) / 2) := le_trans hl_le_H_real hH_le_half_real
  have hbase_self : l ≠ 1 →
      frobeniusDegAvg ((p : ℝ) ^ a) (l : ℝ) (l : ℝ) ≤ acdSubfield k G := by
    intro hl1
    rw [hacd]
    exact frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 hl_ge1_real (by positivity) hl_le_H_real
  have hbase_one3 : l = 1 →
      3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) ≤ acdSubfield k G := by
    intro hl1
    rw [hacd, hl1, Nat.cast_one]
    have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 le_rfl (by norm_num)
      (by exact_mod_cast hH_ge3 : (3 : ℝ) ≤ (Nat.card H : ℝ))
    have hval : frobeniusDegAvg ((p : ℝ) ^ a) 1 3 = 3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) := by
      rw [frobeniusDegAvg_apply]
      ring
    linarith
  have hbase_one5 : l = 1 → ¬ 3 ∣ Nat.card H →
      5 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 4) ≤ acdSubfield k G := by
    intro hl1 hndvd3
    have hH_ge5 : 5 ≤ Nat.card H := by
      obtain ⟨m, hm⟩ := hoddH
      omega
    rw [hacd, hl1, Nat.cast_one]
    have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 le_rfl (by norm_num)
      (by exact_mod_cast hH_ge5 : (5 : ℝ) ≤ (Nat.card H : ℝ))
    have hval : frobeniusDegAvg ((p : ℝ) ^ a) 1 5 = 5 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 4) := by
      rw [frobeniusDegAvg_apply]
      ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) p ≡ 1 (mod 3) and 3 ∣ t
    intro _ h3t
    have hmono_a := three_mul_add_two_div_le_pow hp ha_pos
    by_cases hl1 : l = 1
    · have hndvd3 : ¬ 3 ∣ Nat.card H := by
        intro h3H
        have h3l : 3 ∣ l := hl_gcd ▸ Nat.dvd_gcd h3H h3t
        rw [hl1] at h3l
        omega
      have h1 := hbase_one5 hl1 hndvd3
      have h2 := three_mul_add_two_div_le_five_mul_div (by linarith : (1 : ℝ) ≤ (p : ℝ) ^ a)
      linarith
    · have hl_ge3 : (3 : ℝ) ≤ (l : ℝ) := by
        obtain ⟨m, hm⟩ := hl_odd
        exact_mod_cast (by omega : 3 ≤ l)
      have h1 := hbase_self hl1
      have h2 := three_mul_add_two_div_le_frobeniusDegAvg_self
        (by exact_mod_cast hpa_ge7 : (7 : ℝ) ≤ (p : ℝ) ^ a) ⟨hl_ge3, hl_le_half_real⟩
      linarith
  · -- (2) p ≡ 2 (mod 3), (p - 1)/2 ∤ t, and 3 ∣ t
    intro hp2 _ h3t
    have ht_dvd_H : t ∣ Nat.card H := rootOrderLcm_dvd
    have h3_dvd_sub : 3 ∣ p ^ a - 1 :=
      dvd_trans h3t (dvd_trans ht_dvd_H (dvd_of_mul_left_dvd h2H_dvd))
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at h3_dvd_sub
      omega
    have hp_ge5 : 5 ≤ p := by
      obtain ⟨m, hm⟩ := hp_odd
      have hp2' := hp.two_le
      omega
    have hpa_ge25 : 25 ≤ p ^ a := by
      calc
        25 = 5 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge5 2
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge2
    have h3l : 3 ∣ l := hl_gcd ▸ Nat.dvd_gcd (dvd_trans h3t ht_dvd_H) h3t
    have hl_ge3 : 3 ≤ l := Nat.le_of_dvd (by omega) h3l
    have hl_ne1 : l ≠ 1 := by omega
    have hmono_a := three_mul_sq_add_two_div_le_pow hp ha_ge2
    by_cases hl3 : l = 3
    · have h1 := hbase_self hl_ne1
      rw [hl3, Nat.cast_ofNat, frobeniusDegAvg_self] at h1
      have hval : (3 : ℝ) * (3 + (p : ℝ) ^ a - 1) / (3 ^ 2 + (p : ℝ) ^ a - 1) =
          3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8) := by ring
      linarith
    · have hl_ge5 : (5 : ℝ) ≤ (l : ℝ) := by
        obtain ⟨m, hm⟩ := hl_odd
        exact_mod_cast (by omega : 5 ≤ l)
      have h1 := hbase_self hl_ne1
      have h2 := three_mul_sub_one_div_le_frobeniusDegAvg_self
        (by exact_mod_cast (by omega : 11 ≤ p ^ a)) ⟨hl_ge5, hl_le_half_real⟩
      have h3 := three_mul_sq_sub_one_div_le_pow hp ha_ge2
      have h4 : 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) ≤
          3 * ((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp2_ge : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by
          have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge5
          nlinarith
        nlinarith
      linarith
  · -- (3) p ≡ 2 (mod 3) and (p - 1)/2 ∣ t
    intro hp2 hhalf_dvd
    have hp_ge5 : 5 ≤ p := by
      obtain ⟨m, hm⟩ := hp_odd
      have hp2' := hp.two_le
      omega
    have hhalf_ge2 : 2 ≤ (p - 1) / 2 := by omega
    have hhalf_dvd_H : (p - 1) / 2 ∣ Nat.card H :=
      dvd_trans hhalf_dvd rootOrderLcm_dvd
    have hhalf_odd : Odd ((p - 1) / 2) := hoddH.of_dvd_nat hhalf_dvd_H
    have hhalf_ge3 : 3 ≤ (p - 1) / 2 := by
      obtain ⟨m, hm⟩ := hhalf_odd
      omega
    have hhalf_dvd_l : (p - 1) / 2 ∣ l := hl_gcd ▸ Nat.dvd_gcd hhalf_dvd_H hhalf_dvd
    have hl_ge3 : 3 ≤ l := le_trans hhalf_ge3 (Nat.le_of_dvd (by omega) hhalf_dvd_l)
    have hl_ge5 : 5 ≤ l := by
      obtain ⟨m, hm⟩ := hl_odd
      obtain ⟨r, hr⟩ := hhalf_odd
      have h3 : (p - 1) / 2 ≠ 3 := by
        intro h3'
        obtain ⟨k', hk'⟩ := hp_odd
        have hp7 : p = 7 := by omega
        subst hp7
        revert hp2; decide
      have h5 : 5 ≤ (p - 1) / 2 := by omega
      exact le_trans h5 (Nat.le_of_dvd (by omega) hhalf_dvd_l)
    have hpa_ge11 : 11 ≤ p ^ a := by omega
    have h1 := hbase_self (by omega : l ≠ 1)
    have h2 := three_mul_sub_one_div_le_frobeniusDegAvg_self
      (by exact_mod_cast hpa_ge11) ⟨by exact_mod_cast hl_ge5, hl_le_half_real⟩
    have h3 := three_mul_sub_one_div_le_pow hp ha_pos
    linarith
  · -- (4) p ≡ 1 (mod 3) and 3 ∤ t
    intro hp1 hn3t
    have hp_ge7 : 7 ≤ p := by
      obtain ⟨m, hm⟩ := hp_odd
      have hp2 := hp.two_le
      omega
    have hmono_a := three_mul_div_add_two_le_pow hp ha_pos
    by_cases hl1 : l = 1
    · have h1 := hbase_one3 hl1
      linarith
    · have hn3l : ¬ 3 ∣ l := fun h3l ↦ hn3t (dvd_trans h3l hl_dvd_t)
      have hl_ge5 : 5 ≤ l := by
        obtain ⟨m, hm⟩ := hl_odd
        omega
      have hquarter : l ≤ (p ^ a - 1) / 4 := by
        obtain ⟨q, hq⟩ := h2l_dvd
        have hq_ne0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hq
          omega
        have hq_ne1 : q ≠ 1 := by
          intro hq1
          rw [hq1, mul_one] at hq
          have h3_sub : 3 ∣ p ^ a - 1 := by
            have : p ^ a % 3 = 1 := by
              rw [Nat.pow_mod, hp1, one_pow]
              norm_num
            omega
          rw [hq] at h3_sub
          exact hn3l ((Nat.Prime.dvd_mul Nat.prime_three).mp h3_sub |>.resolve_left (by decide))
        have hq_ge2 : 2 ≤ q := by omega
        have h4l : 4 * l ≤ p ^ a - 1 := by
          calc
            4 * l = 2 * l * 2 := by ring
            _ ≤ 2 * l * q := Nat.mul_le_mul_left _ hq_ge2
            _ = p ^ a - 1 := hq.symm
        omega
      have hquarter_real : (l : ℝ) ≤ (((p : ℝ) ^ a - 1) / 4) := by
        rw [le_div_iff₀ (by norm_num)]
        have h4l : (4 * l : ℕ) ≤ p ^ a - 1 := by omega
        have h4l' : (4 : ℝ) * (l : ℝ) ≤ ((p ^ a - 1 : ℕ) : ℝ) := by exact_mod_cast h4l
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h4l'
        linarith
      have h1 := hbase_self hl1
      have h2 := five_mul_add_four_div_le_frobeniusDegAvg_self
        (by exact_mod_cast (by omega : 21 ≤ p ^ a)) ⟨by exact_mod_cast hl_ge5, hquarter_real⟩
      have hp_real : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge7
      by_cases ha1 : a = 1
      · have hp_ge31 : 31 ≤ p := by
          have hp21 : 21 ≤ p := by
            rw [ha1, pow_one] at hquarter
            omega
          obtain ⟨m, hm⟩ := hp_odd
          have h25 : p ≠ 25 := fun h25 ↦ by rw [h25] at hp; exact absurd hp (by decide)
          by_contra hlt31
          interval_cases p <;> omega
        have h3 := five_mul_add_four_div_add_twenty_four_le_of_le
          (by positivity : (0 : ℝ) < (p : ℝ))
          (by exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) p : (p : ℝ) ≤ (p : ℝ) ^ a)
        have h4 : 3 * (p : ℝ) / ((p : ℝ) + 2) ≤ 5 * ((p : ℝ) + 4) / ((p : ℝ) + 24) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp31 : (31 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge31
          nlinarith
        linarith
      · have ha2 : 2 ≤ a := by omega
        have hp2_le_pa : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ a := by
          exact_mod_cast (Nat.pow_le_pow_right hp.pos ha2 : p ^ 2 ≤ p ^ a)
        have h3 := five_mul_add_four_div_add_twenty_four_le_of_le
          (by positivity : (0 : ℝ) < (p : ℝ) ^ 2) hp2_le_pa
        have h4 : 3 * (p : ℝ) / ((p : ℝ) + 2) ≤ 5 * ((p : ℝ) ^ 2 + 4) / ((p : ℝ) ^ 2 + 24) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hfact : 5 * ((p : ℝ) ^ 2 + 4) * ((p : ℝ) + 2) - 3 * (p : ℝ) * ((p : ℝ) ^ 2 + 24) =
              2 * ((p : ℝ) - 7) * ((p : ℝ) ^ 2 + 12 * (p : ℝ) + 58) + 852 := by ring
          have hpos : 0 ≤ 2 * ((p : ℝ) - 7) * ((p : ℝ) ^ 2 + 12 * (p : ℝ) + 58) + 852 := by
            nlinarith
          linarith
        linarith
  · -- (5) p ≡ 2 (mod 3), (p - 1)/2 ∤ t, and 3 ∤ t
    intro hp2 hnhalf hn3t
    have hp_ge5 : 5 ≤ p := by
      obtain ⟨m, hm⟩ := hp_odd
      have hp2' := hp.two_le
      omega
    by_cases hl1 : l = 1
    · have h1 := hbase_one3 hl1
      by_cases ha2 : 2 ≤ a
      · have h2 := three_mul_sq_div_add_two_le_pow hp ha2
        linarith
      · have ha1 : a = 1 := by omega
        have hndvd3 : ¬ 3 ∣ Nat.card H := by
          intro h3H
          have h3_sub : 3 ∣ p ^ a - 1 := dvd_trans h3H (dvd_of_mul_left_dvd h2H_dvd)
          rw [ha1, pow_one] at h3_sub
          omega
        have h2 := hbase_one5 hl1 hndvd3
        rw [ha1, pow_one] at h2
        have h3 : 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) ≤ 5 * (p : ℝ) / ((p : ℝ) + 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge5
          have hfact : 5 * (p : ℝ) * ((p : ℝ) ^ 2 + 2) - 3 * (p : ℝ) ^ 2 * ((p : ℝ) + 4) =
              2 * (p : ℝ) * (((p : ℝ) - 3) ^ 2 - 4) := by ring
          have hpos : 0 ≤ 2 * (p : ℝ) * (((p : ℝ) - 3) ^ 2 - 4) :=
            mul_nonneg (by positivity) (by nlinarith)
          linarith
        linarith
    · have hn3l : ¬ 3 ∣ l := fun h3l ↦ hn3t (dvd_trans h3l hl_dvd_t)
      have hl_ge5 : 5 ≤ l := by
        obtain ⟨m, hm⟩ := hl_odd
        omega
      by_cases hquarter : l ≤ (p ^ a - 1) / 4
      · have hquarter_real : (l : ℝ) ≤ (((p : ℝ) ^ a - 1) / 4) := by
          rw [le_div_iff₀ (by norm_num)]
          have h4l : (4 * l : ℕ) ≤ p ^ a - 1 := by omega
          have h4l' : (4 : ℝ) * (l : ℝ) ≤ ((p ^ a - 1 : ℕ) : ℝ) := by exact_mod_cast h4l
          rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h4l'
          linarith
        have h1 := hbase_self hl1
        have h2 := five_mul_add_four_div_le_frobeniusDegAvg_self
          (by exact_mod_cast (by omega : 21 ≤ p ^ a)) ⟨by exact_mod_cast hl_ge5, hquarter_real⟩
        by_cases ha1 : a = 1
        · have hp26 : 26 ≤ p := by
            have hp21 : 21 ≤ p := by
              rw [ha1, pow_one] at hquarter
              omega
            have hne23 : p ≠ 23 := by
              intro hp23
              subst hp23
              have h2l_22 : 2 * l ∣ 22 := by
                have := h2l_dvd
                rw [ha1, pow_one] at this
                exact this
              have hl11 : l ∣ 11 :=
                (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by simpa using h2l_22)
              have hq_le5 : l ≤ 5 := by
                rw [ha1, pow_one] at hquarter
                omega
              have hl_le11 := Nat.le_of_dvd (by norm_num) hl11
              interval_cases l
              omega
            obtain ⟨m, hm⟩ := hp_odd
            by_contra hlt26
            interval_cases p <;> omega
          have h3 := five_mul_add_four_div_add_twenty_four_le_of_le
            (by positivity : (0 : ℝ) < (p : ℝ))
            (by exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) p : (p : ℝ) ≤ (p : ℝ) ^ a)
          have h4 := three_mul_sq_div_lt_five_mul_add_four_div
            (by exact_mod_cast hp26 : (26 : ℝ) ≤ (p : ℝ))
          linarith
        · have ha2 : 2 ≤ a := by omega
          have hp2_le_pa : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ a := by
            exact_mod_cast (Nat.pow_le_pow_right hp.pos ha2 : p ^ 2 ≤ p ^ a)
          have h3 := five_mul_add_four_div_add_twenty_four_le_of_le
            (by positivity : (0 : ℝ) < (p : ℝ) ^ 2) hp2_le_pa
          have h4 : 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) ≤
              5 * ((p : ℝ) ^ 2 + 4) / ((p : ℝ) ^ 2 + 24) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hp2_ge : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by
              have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge5
              nlinarith
            nlinarith
          linarith
      · -- Here ¬ (l ≤ (p ^ a - 1) / 4), so 2 * l = p ^ a - 1, forcing a ≥ 3.
        obtain ⟨q, hq⟩ := h2l_dvd
        have hq_eq1 : q = 1 := by
          by_contra hq_ne1
          have hq_ne0 : q ≠ 0 := by
            intro hq0
            rw [hq0, mul_zero] at hq
            omega
          have hq_ge2 : 2 ≤ q := by omega
          have h4l : 4 * l ≤ p ^ a - 1 := by
            calc
              4 * l = 2 * l * 2 := by ring
              _ ≤ 2 * l * q := Nat.mul_le_mul_left _ hq_ge2
              _ = p ^ a - 1 := hq.symm
          exact hquarter (by omega)
        rw [hq_eq1, mul_one] at hq
        have ha_ne1 : a ≠ 1 := by
          intro ha1
          rw [ha1, pow_one] at hq
          have hhalf_eq : (p - 1) / 2 = l := by omega
          exact hnhalf (hhalf_eq ▸ hl_dvd_t)
        have ha_odd : Odd a := by
          by_contra ha_even
          rw [Nat.not_odd_iff_even] at ha_even
          obtain ⟨b, hb⟩ := ha_even
          have h3_sub : 3 ∣ p ^ a - 1 := by
            have hmod : p ^ a % 3 = 1 := by
              rw [hb, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod (a := p) (b := 2), hp2]
              norm_num
            omega
          rw [hq] at h3_sub
          exact hn3l ((Nat.Prime.dvd_mul Nat.prime_three).mp h3_sub |>.resolve_left (by decide))
        have ha_ge3 : 3 ≤ a := by
          obtain ⟨m, hm⟩ := ha_odd
          omega
        have hp_ge5_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge5
        have hpa_ge11 : 11 ≤ p ^ a := by
          calc
            11 ≤ 5 ^ 3 := by norm_num
            _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge5 3
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge3
        have h1 := hbase_self hl1
        have h2 := three_mul_sub_one_div_le_frobeniusDegAvg_self
          (by exact_mod_cast hpa_ge11) ⟨by exact_mod_cast hl_ge5, hl_le_half_real⟩
        have h3 := three_mul_pow_sub_one_div_mono hp ha_ge3
        have h4 : 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) ≤
            3 * ((p : ℝ) ^ 3 - 1) / ((p : ℝ) ^ 3 + 3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hfact : 3 * ((p : ℝ) ^ 3 - 1) * ((p : ℝ) ^ 2 + 2) -
              3 * (p : ℝ) ^ 2 * ((p : ℝ) ^ 3 + 3) =
              3 * ((p : ℝ) ^ 2 * (2 * (p : ℝ) - 4) - 2) := by ring
          have hpos : 0 ≤ 3 * ((p : ℝ) ^ 2 * (2 * (p : ℝ) - 4) - 2) := by
            have hp2_ge : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            nlinarith
          linarith
        linarith

/-- **Lemma 3.2** (repaired) of Elsharif–Lewis (`arXiv:2203.12704` v1):
When $G = HV$ has odd order with $V$ an elementary abelian $3$-group, $H$ nontrivial abelian
acting faithfully and irreducibly on $V$, and $k \le \mathbb{C}$ containing a primitive $3$rd
root of unity:
1. If $\neg (A^k(H) = 1 \wedge (|H| = 13 \vee |H| = 121))$, then
   $\mathrm{acd}_k(G) \ge 182 / 61$.
2. Unconditionally, $\mathrm{acd}_k(G) \ge 13 / 5$. -/
theorem abelian_complement_p3_acdSubfield_ge {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    (hV : IsElemAbelianPGroup 3 V)
    [Nontrivial H] [IsMulCommutative H]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) :
    (¬ (charKernelSubfield k H = ⊥ ∧ (Nat.card H = 13 ∨ Nat.card H = 121)) →
        (182 : ℝ) / 61 ≤ acdSubfield k G) ∧
      (13 : ℝ) / 5 ≤ acdSubfield k G := by
  obtain ⟨a, ha_pos, ha_card, _, hoddH, hH_ge3, h2H_dvd, hH_le_half, hpa_ge7, _, hacd⟩ :=
    frobenius_abelian_params hodd V H hVH Nat.prime_three hV hfaith hirr k hk
  set l := (charKernelSubfield k H).index
  have hl_pos : 1 ≤ l := Subgroup.index_pos
  have hl_dvd_H : l ∣ Nat.card H := Subgroup.index_dvd_card (charKernelSubfield k H)
  have hl_le_H : l ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos hl_dvd_H
  have hl_odd : Odd l := hoddH.of_dvd_nat hl_dvd_H
  have hn3_H : ¬ 3 ∣ Nat.card H := by
    intro h3H
    have h3_sub : 3 ∣ 3 ^ a - 1 := dvd_trans h3H (dvd_of_mul_left_dvd h2H_dvd)
    have h3_pow : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
    have h3_1 : 3 ∣ 1 := (Nat.dvd_add_iff_right h3_sub).mpr
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ a)])
    omega
  have hH_ge5 : 5 ≤ Nat.card H := by
    obtain ⟨m, hm⟩ := hoddH
    omega
  have hq_gt1 : (1 : ℝ) < (3 : ℝ) ^ a := by exact_mod_cast (by omega : 1 < 3 ^ a)
  have hl_ge1_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
  have hl_le_H_real : (l : ℝ) ≤ (Nat.card H : ℝ) := by exact_mod_cast hl_le_H
  have hH_le_half_real : (Nat.card H : ℝ) ≤ (((3 : ℝ) ^ a - 1) / 2) := by
    rw [le_div_iff₀ (by norm_num)]
    have h2 : (2 * Nat.card H : ℕ) ≤ 3 ^ a - 1 := Nat.le_of_dvd (by omega) h2H_dvd
    have h2' : (2 : ℝ) * (Nat.card H : ℝ) ≤ ((3 ^ a - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h2'
    push_cast at h2'
    linarith
  have hge_182_of_a6 : 6 ≤ a → (182 : ℝ) / 61 ≤ acdSubfield k G := by
    intro ha6
    have ha1 : 1 ≤ a := by omega
    have hpa_ge11 : 11 ≤ 3 ^ a := by
      calc
        11 ≤ 3 ^ 6 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha6
    have h36 : (3 : ℝ) ^ 6 ≤ (3 : ℝ) ^ a := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) ha6 : 3 ^ 6 ≤ 3 ^ a)
    have h3_sub : (182 : ℝ) / 61 ≤ 3 * ((3 : ℝ) ^ a - 1) / ((3 : ℝ) ^ a + 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    by_cases hl1 : l = 1
    · rw [hacd, hl1, Nat.cast_one]
      have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 le_rfl (by norm_num)
        (by exact_mod_cast hH_ge5 : (5 : ℝ) ≤ (Nat.card H : ℝ))
      have hval : frobeniusDegAvg ((3 : ℝ) ^ a) 1 5 = 5 * (3 : ℝ) ^ a / ((3 : ℝ) ^ a + 4) := by
        rw [frobeniusDegAvg_apply]
        ring
      have h5_ge : (182 : ℝ) / 61 ≤ 5 * (3 : ℝ) ^ a / ((3 : ℝ) ^ a + 4) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    · have hl_ge5 : (5 : ℝ) ≤ (l : ℝ) := by
        obtain ⟨m, hm⟩ := hl_odd
        have hn3l : ¬ 3 ∣ l := fun h3l ↦ hn3_H (dvd_trans h3l hl_dvd_H)
        exact_mod_cast (by omega : 5 ≤ l)
      rw [hacd]
      have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 hl_ge1_real
        (by positivity) hl_le_H_real
      have h2 := three_mul_sub_one_div_le_frobeniusDegAvg_self
        (by exact_mod_cast hpa_ge11) ⟨hl_ge5, le_trans hl_le_H_real hH_le_half_real⟩
      linarith
  have hge_13_5 : (13 : ℝ) / 5 ≤ acdSubfield k G := by
    have ha_ge3 : 3 ≤ a := by
      by_contra hlt
      interval_cases a <;> omega
    have hpa_ge11 : 11 ≤ 3 ^ a := by
      calc
        11 ≤ 3 ^ 3 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha_ge3
    have h33 : (3 : ℝ) ^ 3 ≤ (3 : ℝ) ^ a := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) ha_ge3 : 3 ^ 3 ≤ 3 ^ a)
    have h3_sub : (13 : ℝ) / 5 ≤ 3 * ((3 : ℝ) ^ a - 1) / ((3 : ℝ) ^ a + 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    by_cases hl1 : l = 1
    · rw [hacd, hl1, Nat.cast_one]
      have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 le_rfl (by norm_num)
        (by exact_mod_cast hH_ge5 : (5 : ℝ) ≤ (Nat.card H : ℝ))
      have hval : frobeniusDegAvg ((3 : ℝ) ^ a) 1 5 = 5 * (3 : ℝ) ^ a / ((3 : ℝ) ^ a + 4) := by
        rw [frobeniusDegAvg_apply]
        ring
      have h5_ge : (13 : ℝ) / 5 ≤ 5 * (3 : ℝ) ^ a / ((3 : ℝ) ^ a + 4) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    · have hl_ge5 : (5 : ℝ) ≤ (l : ℝ) := by
        obtain ⟨m, hm⟩ := hl_odd
        have hn3l : ¬ 3 ∣ l := fun h3l ↦ hn3_H (dvd_trans h3l hl_dvd_H)
        exact_mod_cast (by omega : 5 ≤ l)
      rw [hacd]
      have hmono := frobeniusDegAvg_le_frobeniusDegAvg_of_le hq_gt1 hl_ge1_real
        (by positivity) hl_le_H_real
      have h2 := three_mul_sub_one_div_le_frobeniusDegAvg_self
        (by exact_mod_cast hpa_ge11) ⟨hl_ge5, le_trans hl_le_H_real hH_le_half_real⟩
      linarith
  refine ⟨?_, hge_13_5⟩
  intro hnot_exc
  by_cases ha6 : 6 ≤ a
  · exact hge_182_of_a6 ha6
  · have ha_lt6 : a < 6 := by omega
    have ha_ge3 : 3 ≤ a := by
      by_contra hlt
      interval_cases a <;> omega
    have hH_le_121 : Nat.card H ≤ 121 := by
      have : 3 ^ a ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- For `3 ≤ a ≤ 5`, the only odd divisors `≥ 5` of `3 ^ a - 1` are `5, 11, 13, 121`.
    have hH_cases : Nat.card H = 5 ∨ Nat.card H = 11 ∨ Nat.card H = 13 ∨ Nat.card H = 121 := by
      obtain ⟨mH, hmH⟩ := hoddH
      interval_cases a
      · -- a = 3: 2 * |H| ∣ 26
        have hdvd : Nat.card H ∣ 13 :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by simpa using h2H_dvd)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases h : Nat.card H <;> omega
      · -- a = 4: 2 * |H| ∣ 80
        have hdvd : Nat.card H ∣ 40 :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by simpa using h2H_dvd)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases h : Nat.card H <;> omega
      · -- a = 5: 2 * |H| ∣ 242
        have hdvd : Nat.card H ∣ 121 :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by simpa using h2H_dvd)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases h : Nat.card H <;> omega
    -- Check all remaining `(a, |H|, l)` combinations explicitly.
    have hker_bot_iff : charKernelSubfield k H = ⊥ ↔ l = Nat.card H := by
      constructor
      · intro hbot
        dsimp [l]
        rw [hbot]
        exact Subgroup.index_bot
      · intro hidx
        exact subgroup_eq_bot_of_index_eq_card (charKernelSubfield k H) hidx
    rw [hacd]
    rcases hH_cases with hH | hH | hH | hH
    · -- |H| = 5 ⇒ a ≥ 4
      have ha4 : 4 ≤ a := by
        rw [hH] at h2H_dvd
        interval_cases a <;> omega
      have h34_nat : 81 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) ha4
      have h34 : (81 : ℝ) ≤ (3 : ℝ) ^ a := by exact_mod_cast h34_nat
      have hl5 : l ∣ 5 := hH ▸ hl_dvd_H
      have hl_le5 : l ≤ 5 := Nat.le_of_dvd (by norm_num) hl5
      interval_cases l <;> try omega
      · rw [Nat.cast_one, hH, Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num at h34 ⊢
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      · rw [hH, Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num at h34 ⊢
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
    · -- |H| = 11 ⇒ a = 5
      have ha5 : a = 5 := by
        rw [hH] at h2H_dvd
        interval_cases a <;> omega
      rw [ha5, hH]
      have hl11 : l ∣ 11 := hH ▸ hl_dvd_H
      have hl_le11 : l ≤ 11 := Nat.le_of_dvd (by norm_num) hl11
      interval_cases l <;> try omega
      · rw [Nat.cast_one, Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num
      · rw [Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num
    · -- |H| = 13 ⇒ l ≠ 13 (by hnot_exc), so l = 1 and a ≥ 3
      have hl_ne13 : l ≠ 13 :=
        fun hl13 ↦ hnot_exc ⟨hker_bot_iff.mpr (hl13.trans hH.symm), Or.inl hH⟩
      have hl13 : l ∣ 13 := hH ▸ hl_dvd_H
      have hl_le13 : l ≤ 13 := Nat.le_of_dvd (by norm_num) hl13
      interval_cases l <;> try omega
      rw [Nat.cast_one, hH, Nat.cast_ofNat, frobeniusDegAvg_apply]
      have h33_nat : 27 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) ha_ge3
      have h33 : (27 : ℝ) ≤ (3 : ℝ) ^ a := by exact_mod_cast h33_nat
      norm_num at h33 ⊢
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · -- |H| = 121 ⇒ a = 5 and l ≠ 121 (by hnot_exc), so l = 1 or l = 11
      have ha5 : a = 5 := by
        rw [hH] at h2H_dvd
        interval_cases a <;> omega
      have hl_ne121 : l ≠ 121 :=
        fun hl121 ↦ hnot_exc ⟨hker_bot_iff.mpr (hl121.trans hH.symm), Or.inr hH⟩
      rw [ha5, hH]
      have hl121 : l ∣ 121 := hH ▸ hl_dvd_H
      have hl_le121 : l ≤ 121 := Nat.le_of_dvd (by norm_num) hl121
      interval_cases l <;> try omega
      · rw [Nat.cast_one, Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num
      · rw [Nat.cast_ofNat, frobeniusDegAvg_apply]
        norm_num

/-- **Counterexample for Lemma 3.2 of `arXiv:2203.12704` v1**:
Let $F = \mathbb{F}_{3^5}$ ($|F| = 243$), $H_0 = \{u \in F^\times \mid u^{121} = 1\} \cong C_{121}$,
and $G = \mathrm{Additive}(F) \rtimes H_0$ of odd order $243 \cdot 121 = 29403$. For $k = \top$
($\mathbb{C}$), $G$ satisfies every hypothesis of Lemma 3.2 with $A^k(H) = 1$ and
$|H| = 121 \ne 13$, yet $\mathrm{acd}_{\mathbb{C}}(G) = 121 / 41 < 182 / 61$. -/
theorem erratum_lem3_2_counterexample_C121 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (V H : Subgroup G) (_ : V.Normal),
      Odd (Nat.card G) ∧
      V.IsComplement' H ∧
      IsElemAbelianPGroup 3 V ∧
      Nontrivial H ∧
      IsMulCommutative H ∧
      IsFaithfulConjAction V H ∧
      IsIrredConjModule V H ∧
      (∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ (⊤ : Subfield ℂ)) ∧
      charKernelSubfield (⊤ : Subfield ℂ) H = ⊥ ∧
      Nat.card H = 121 ∧
      acdSubfield (⊤ : Subfield ℂ) G = (121 : ℝ) / 41 ∧
      acdSubfield (⊤ : Subfield ℂ) G < (182 : ℝ) / 61 := by
  classical
  let F35 := GaloisField 3 5
  have : Fintype F35 := Fintype.ofFinite F35
  have hF_card : Nat.card F35 = 243 := by
    rw [GaloisField.card 3 5 (by decide)]
    norm_num
  have hFu_card : Nat.card F35ˣ = 242 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units F35, ← Nat.card_eq_fintype_card, hF_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F35ˣ)
  have hord_g : orderOf g = 242 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hFu_card]
  let H₀ : Subgroup F35ˣ := Subgroup.zpowers (g ^ 2)
  have hord_g2 : orderOf (g ^ 2) = 121 := by
    rw [orderOf_pow g, hord_g]
    norm_num
  have hH₀_card : Nat.card H₀ = 121 := by
    rw [Nat.card_zpowers, hord_g2]
  let φ : H₀ →* MulAut (Multiplicative F35) :=
    { toFun := fun u ↦
        { toFun := fun x ↦ Multiplicative.ofAdd ((u.1 : F35) * Multiplicative.toAdd x)
          invFun := fun x ↦ Multiplicative.ofAdd ((u.1⁻¹ : F35ˣ) * Multiplicative.toAdd x)
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp
          map_mul' := fun x y ↦ by
            change Multiplicative.ofAdd ((u.1 : F35) * (Multiplicative.toAdd x +
              Multiplicative.toAdd y)) =
              Multiplicative.ofAdd ((u.1 : F35) * Multiplicative.toAdd x) *
                Multiplicative.ofAdd ((u.1 : F35) * Multiplicative.toAdd y)
            rw [mul_add, ofAdd_add] }
      map_one' := by
        ext x
        simp
      map_mul' := fun u v ↦ by
        ext x
        simp [mul_assoc] }
  let G := Multiplicative F35 ⋊[φ] H₀
  let V : Subgroup G := MonoidHom.range SemidirectProduct.inl
  let H : Subgroup G := MonoidHom.range SemidirectProduct.inr
  have hconj_inr_inl : ∀ (u : H₀) (x : Multiplicative F35),
      (SemidirectProduct.inr u : G) * SemidirectProduct.inl x * (SemidirectProduct.inr u)⁻¹ =
        SemidirectProduct.inl (φ u x) := by
    intro u x
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  have hV_norm : V.Normal :=
    { conj_mem := fun v hv g ↦ by
        obtain ⟨x, rfl⟩ := hv
        refine ⟨SemidirectProduct.left
          ((g : Multiplicative F35 ⋊[φ] H₀) * SemidirectProduct.inl x * g⁻¹), ?_⟩
        apply SemidirectProduct.ext
        · rfl
        · change (SemidirectProduct.inl _ : Multiplicative F35 ⋊[φ] H₀).right =
            SemidirectProduct.right
              ((g : Multiplicative F35 ⋊[φ] H₀) * SemidirectProduct.inl x * g⁻¹)
          rw [SemidirectProduct.right_inl, SemidirectProduct.mul_right,
            SemidirectProduct.mul_right, SemidirectProduct.right_inl,
            SemidirectProduct.inv_right, mul_one, mul_inv_cancel] }
  have hVH : V.IsComplement' H := by
    rw [Subgroup.isComplement'_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, x₁, hx₁⟩, ⟨_, u₁, hu₁⟩⟩ ⟨⟨_, x₂, hx₂⟩, ⟨_, u₂, hu₂⟩⟩ heq
      dsimp only at heq
      rw [← hx₁, ← hu₁, ← hx₂, ← hu₂] at heq
      have hleft : x₁ = x₂ := by
        have hl : (SemidirectProduct.inl x₁ * SemidirectProduct.inr u₁ :
            Multiplicative F35 ⋊[φ] H₀).left =
            (SemidirectProduct.inl x₂ * SemidirectProduct.inr u₂ :
              Multiplicative F35 ⋊[φ] H₀).left :=
          congrArg SemidirectProduct.left heq
        simpa [SemidirectProduct.mul_left] using hl
      have hright : u₁ = u₂ := by
        have hr : (SemidirectProduct.inl x₁ * SemidirectProduct.inr u₁ :
            Multiplicative F35 ⋊[φ] H₀).right =
            (SemidirectProduct.inl x₂ * SemidirectProduct.inr u₂ :
              Multiplicative F35 ⋊[φ] H₀).right :=
          congrArg SemidirectProduct.right heq
        simpa [SemidirectProduct.mul_right] using hr
      subst hleft hright
      have hv_eq : (⟨_, x₁, hx₁⟩ : V) = ⟨_, x₁, hx₂⟩ := Subtype.ext (hx₁.symm.trans hx₂)
      have hh_eq : (⟨_, u₁, hu₁⟩ : H) = ⟨_, u₁, hu₂⟩ := Subtype.ext (hu₁.symm.trans hu₂)
      exact Prod.ext hv_eq hh_eq
    · intro g
      refine ⟨⟨⟨SemidirectProduct.inl g.left, g.left, rfl⟩,
        ⟨SemidirectProduct.inr g.right, g.right, rfl⟩⟩, ?_⟩
      exact SemidirectProduct.inl_left_mul_inr_right g
  have heq_prod : G ≃ F35 × H₀ :=
    { toFun := fun g ↦ (Multiplicative.toAdd g.left, g.right)
      invFun := fun p ↦ ⟨Multiplicative.ofAdd p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite G := Finite.of_equiv (F35 × H₀) heq_prod.symm
  have hG_card : Nat.card G = 29403 := by
    rw [Nat.card_congr heq_prod, Nat.card_prod, hF_card, hH₀_card]
  let eH : H₀ ≃* H := MulEquiv.ofBijective SemidirectProduct.inr.rangeRestrict
    ⟨fun a b hab ↦ SemidirectProduct.inr_injective (congrArg Subtype.val hab),
      SemidirectProduct.inr.rangeRestrict_surjective⟩
  let eV : Multiplicative F35 ≃* V := MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
    ⟨fun a b hab ↦ SemidirectProduct.inl_injective (congrArg Subtype.val hab),
      SemidirectProduct.inl.rangeRestrict_surjective⟩
  have hH_card : Nat.card H = 121 := by
    rw [← Nat.card_congr eH.toEquiv, hH₀_card]
  have hV_card : Nat.card V = 243 := by
    rw [← Nat.card_congr eV.toEquiv, Nat.card_congr Multiplicative.toAdd, hF_card]
  have hV_elem : IsElemAbelianPGroup 3 V := by
    refine ⟨?_, ⟨⟨fun a b ↦ ?_⟩⟩, fun v ↦ ?_⟩
    · exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
    · obtain ⟨x, hx⟩ := a.2
      obtain ⟨y, hy⟩ := b.2
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul]
      congr 1
      exact add_comm (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    · obtain ⟨x, hx⟩ := v.2
      apply Subtype.ext
      rw [Subgroup.coe_pow, ← hx, ← map_pow]
      have h3x : x ^ 3 = 1 := by
        apply Multiplicative.toAdd.injective
        change (3 : ℕ) • Multiplicative.toAdd x = (0 : F35)
        rw [nsmul_eq_mul, CharP.cast_eq_zero F35 3, zero_mul]
      rw [h3x, map_one, Subgroup.coe_one]
  have hfaith : IsFaithfulConjAction V H := by
    rintro ⟨_, u, rfl⟩ hact
    apply Subtype.ext
    suffices hu1 : u = 1 by
      subst hu1
      simp
    apply Subtype.ext
    by_contra hu_ne1
    have h1 := hact
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : F35)), ⟨Multiplicative.ofAdd 1, rfl⟩⟩
    dsimp only at h1
    rw [hconj_inr_inl] at h1
    have hinj := SemidirectProduct.inl_injective h1
    have hmul1 : (u.1 : F35) * 1 = 1 := congrArg Multiplicative.toAdd hinj
    rw [mul_one] at hmul1
    exact hu_ne1 (Units.ext hmul1)
  have hirr : IsIrredConjModule V H := by
    intro W hW
    by_cases hW_bot : W = ⊥
    · exact Or.inl hW_bot
    · right
      rw [eq_top_iff]
      obtain ⟨w₀, hw₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hW_bot
      obtain ⟨x₀', hx₀⟩ := w₀.1.2
      let x₀ : F35 := Multiplicative.toAdd x₀'
      have hx₀_ne0 : x₀ ≠ 0 := by
        intro h0
        apply hw₀_ne
        apply Subtype.ext
        apply Subtype.ext
        have hx₀'1 : x₀' = 1 := Multiplicative.toAdd.injective h0
        rw [← hx₀, hx₀'1, map_one]
        rfl
      -- The `H₀`-orbit of `x₀` gives `121` distinct nonzero elements in the `𝔽₃`-subspace `S`,
      -- so `121 ≤ |S| - 1 = 3 ^ d - 1` (`1 ≤ d ≤ 5`), forcing `d = 5` and `W = ⊤`.
      let S : Submodule (ZMod 3) F35 :=
        { carrier := {y : F35 | (⟨SemidirectProduct.inl (Multiplicative.ofAdd y),
            ⟨Multiplicative.ofAdd y, rfl⟩⟩ : V) ∈ W}
          add_mem' := fun {a b} ha hb ↦ by
            change (⟨SemidirectProduct.inl (Multiplicative.ofAdd (a + b)),
              ⟨Multiplicative.ofAdd (a + b), rfl⟩⟩ : V) ∈ W
            have hmul := W.mul_mem ha hb
            convert hmul using 1
            apply Subtype.ext
            simp [← map_mul, ofAdd_add]
          zero_mem' := by
            change (⟨SemidirectProduct.inl (Multiplicative.ofAdd 0),
              ⟨Multiplicative.ofAdd 0, rfl⟩⟩ : V) ∈ W
            convert W.one_mem
            apply Subtype.ext
            simp [ofAdd_zero]
          smul_mem' := fun c {a} ha ↦ by
            change (⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • a)),
              ⟨Multiplicative.ofAdd (c • a), rfl⟩⟩ : V) ∈ W
            have hpow := W.pow_mem ha c.val
            convert hpow using 1
            apply Subtype.ext
            have hca : c.val • a = c • a := by
              rw [← Nat.cast_smul_eq_nsmul (ZMod 3) c.val a, ZMod.natCast_zmod_val]
            have hinner : Multiplicative.ofAdd (c • a) = Multiplicative.ofAdd a ^ c.val := by
              rw [← hca, ofAdd_nsmul]
            change SemidirectProduct.inl (Multiplicative.ofAdd (c • a)) =
              (SemidirectProduct.inl (Multiplicative.ofAdd a)) ^ c.val
            rw [hinner, map_pow] }
      have hS_H₀ : ∀ (u : H₀) (y : F35), y ∈ S → (u.1 : F35) * y ∈ S := by
        intro u y hy
        change (⟨SemidirectProduct.inl (Multiplicative.ofAdd ((u.1 : F35) * y)),
          ⟨Multiplicative.ofAdd ((u.1 : F35) * y), rfl⟩⟩ : V) ∈ W
        have hconj := hW ⟨SemidirectProduct.inr u, ⟨u, rfl⟩⟩
          ⟨SemidirectProduct.inl (Multiplicative.ofAdd y), ⟨Multiplicative.ofAdd y, rfl⟩⟩ hy
        convert hconj using 1
        apply Subtype.ext
        rw [conjSubgroupAct_apply, hconj_inr_inl]
        rfl
      have hx₀_mem_S : x₀ ∈ S := by
        change (⟨SemidirectProduct.inl (Multiplicative.ofAdd x₀),
          ⟨Multiplicative.ofAdd x₀, rfl⟩⟩ : V) ∈ W
        have : (⟨SemidirectProduct.inl (Multiplicative.ofAdd x₀),
            ⟨Multiplicative.ofAdd x₀, rfl⟩⟩ : V) = w₀.1 := by
          apply Subtype.ext
          simpa [x₀] using hx₀
        rw [this]
        exact w₀.2
      have hS_nt : Nontrivial S := ⟨⟨⟨x₀, hx₀_mem_S⟩, 0,
        fun h ↦ hx₀_ne0 (congrArg Subtype.val h)⟩⟩
      let S_nz := {s : S // ¬ s = 0}
      have h121_le : 121 ≤ Fintype.card S_nz := by
        have hH₀_fin : Fintype.card H₀ = 121 := by
          rw [← Nat.card_eq_fintype_card, hH₀_card]
        rw [← hH₀_fin]
        refine Fintype.card_le_of_injective
          (fun u : H₀ ↦ (⟨⟨(u.1 : F35) * x₀, hS_H₀ u x₀ hx₀_mem_S⟩,
            fun h0 ↦ mul_ne_zero u.1.ne_zero hx₀_ne0 (congrArg Subtype.val h0)⟩ : S_nz))
          (fun u₁ u₂ heq ↦ ?_)
        have hval : (u₁.1 : F35) * x₀ = (u₂.1 : F35) * x₀ :=
          congrArg (fun x : S_nz ↦ (x.1 : F35)) heq
        exact Subtype.ext (Units.ext (mul_right_cancel₀ hx₀_ne0 hval))
      let d := Module.finrank (ZMod 3) S
      have hd_pos : 1 ≤ d := Module.finrank_pos_iff.mpr hS_nt
      have hd_le5 : d ≤ 5 := by
        calc
          d ≤ Module.finrank (ZMod 3) F35 := Submodule.finrank_le S
          _ = 5 := GaloisField.finrank 3 (by norm_num : 5 ≠ 0)
      have hS_card : Fintype.card S = 3 ^ d := by
        rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := S), ZMod.card]
      have hSnz_card : Fintype.card S_nz = 3 ^ d - 1 := by
        have hcompl := Fintype.card_subtype_compl (fun s : S ↦ s = 0)
        simp only [Fintype.card_unique] at hcompl
        rw [hcompl, hS_card]
      rw [hSnz_card] at h121_le
      have hd_eq5 : d = 5 := by
        interval_cases d <;> omega
      have hS_top : S = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (hd_eq5.trans (GaloisField.finrank 3 (by norm_num : 5 ≠ 0)).symm)
      rintro v _
      obtain ⟨x', hx⟩ := v.2
      have hx_mem : Multiplicative.toAdd x' ∈ S := hS_top ▸ Submodule.mem_top
      have hv_eq : (⟨SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x')),
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd x'), rfl⟩⟩ : V) = v := by
        apply Subtype.ext
        simpa using hx
      rwa [← hv_eq]
  have hH_nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hH_comm : IsMulCommutative H :=
    ⟨⟨fun a b ↦ by
      calc
        a * b = eH (eH.symm a) * eH (eH.symm b) := by
          rw [eH.apply_symm_apply, eH.apply_symm_apply]
        _ = eH (eH.symm a * eH.symm b) := (map_mul eH _ _).symm
        _ = eH (eH.symm b * eH.symm a) := congrArg eH (mul_comm _ _)
        _ = eH (eH.symm b) * eH (eH.symm a) := map_mul eH _ _
        _ = b * a := by rw [eH.apply_symm_apply, eH.apply_symm_apply]⟩⟩
  have hH_cyc : IsCyclic H := by
    obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := H₀)
    refine ⟨⟨eH u₀, fun h ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := hu₀ (eH.symm h)
    dsimp only at hk ⊢
    exact ⟨k, by rw [← map_zpow, hk, eH.apply_symm_apply]⟩
  have hk3 : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ (⊤ : Subfield ℂ) :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / 3),
      Complex.isPrimitiveRoot_exp 3 (by norm_num), Subfield.mem_top _⟩
  have hk121 : ∃ ζ : (⊤ : Subfield ℂ), IsPrimitiveRoot (ζ : ℂ) 121 :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 121), Subfield.mem_top _⟩,
      Complex.isPrimitiveRoot_exp 121 (by norm_num)⟩
  have h121_dvd_lcm : 121 ∣ rootOrderLcm (⊤ : Subfield ℂ) 121 :=
    dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by norm_num) (by norm_num) (dvd_refl 121) hk121
  have hl_eq121 : (charKernelSubfield (⊤ : Subfield ℂ) H).index = 121 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (⊤ : Subfield ℂ), hH_card]
    exact Nat.gcd_eq_right h121_dvd_lcm
  have hker_bot : charKernelSubfield (⊤ : Subfield ℂ) H = ⊥ :=
    subgroup_eq_bot_of_index_eq_card (charKernelSubfield (⊤ : Subfield ℂ) H)
      (hl_eq121.trans hH_card.symm)
  obtain ⟨_, _, _, _, hacd_eq⟩ :=
    frobenius_acdSubfield_eq V H hVH Nat.prime_three hV_elem hfaith hirr (⊤ : Subfield ℂ) hk3
  rw [hH_card, hl_eq121, hV_card] at hacd_eq
  have hacd_val : acdSubfield (⊤ : Subfield ℂ) G = (121 : ℝ) / 41 := by
    rw [hacd_eq, frobeniusSubfieldAvg_def]
    push_cast
    norm_num
  refine ⟨G, inferInstance, inferInstance, V, H, hV_norm, ?_, hVH, hV_elem, hH_nt, hH_comm,
    hfaith, hirr, hk3, hker_bot, hH_card, hacd_val, ?_⟩
  · rw [hG_card]
    exact ⟨14701, by norm_num⟩
  · rw [hacd_val]
    norm_num

end AbelianComplement

end Papers.arxiv_2203_12704

end
