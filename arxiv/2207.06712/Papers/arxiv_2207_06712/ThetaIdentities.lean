module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_06712.Defs

import Mathlib.Tactic.Ring

/-!
# Theta-Series Identities and Auxiliary $z$-Parameterization for `arXiv:2207.06712`

Algebraic Ramanujan theta-series identities over $\mathbb{Z}\llbracket q \rrbracket$, the
auxiliary parameter $z = q \psi(q^8)/\varphi(q^4)$, its $U_4$-image
$Y = z(1 + 4z^2)/(1 + 2z)^4$, and the quartic dilation relation $z^4 = Y(q^4)$.

## Main declarations

- `Papers.arxiv_2207_06712.phiNegSeries_mul_eulerProd_two`:
  $\varphi(-q) (q^2; q^2)_\infty = (q; q)_\infty^2$.
- `Papers.arxiv_2207_06712.ramanujanPsi_sq_eq_ramanujanPhi_mul_expand_two`:
  $\psi(q)^2 = \varphi(q) \psi(q^2)$.
- `Papers.arxiv_2207_06712.ramanujanPhi_sq_add_rescale_neg_one`:
  $\varphi(q)^2 + \varphi(-q)^2 = 2 \varphi(q^2)^2$.
- `Papers.arxiv_2207_06712.phiSeries_mul_phiNegSeries`:
  $\varphi(q)\varphi(-q) = \varphi(-q^2)^2$.
- `Papers.arxiv_2207_06712.zSeries`, `Papers.arxiv_2207_06712.ySeries`: the $z$-parameterization
  and its $U_4$-image $Y = z(1 + 4z^2)/(1 + 2z)^4$.
- `Papers.arxiv_2207_06712.xSeries_mul_one_sub_two_z_sq`,
  `Papers.arxiv_2207_06712.zSeries_pow_four_eq_expand_four_ySeries`,
  `Papers.arxiv_2207_06712.one_sub_two_z_mul_one_add_two_z_mul_one_add_four_z_sq`:
  exact $z$-relations for $x$, $z^4$, and $1 - 16 z^4$.

## Source correspondence

Supports the formalization of `main.tex` (`arXiv:2207.06712v1`)
Theorem `modeqntheorem`, equation `L1inx`, and Appendix `relationapu1`–`relationapux3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### 1. Ramanujan $\varphi$ and $\psi$ Identities -/

/-- Gauss's product identity $\varphi(-q)(q^2;q^2)_\infty = (q;q)_\infty^2$. -/
theorem phiNegSeries_mul_eulerProd_two :
    rescale (-1) (ramanujanPhi ℤ) * eulerProd 2 (NeZero.ne 2) = eulerProd 1 one_ne_zero ^ 2 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod, eulerProd_def 2, eulerProd_def 1,
    PowerSeries.expand_one, AlgHom.id_apply]
  conv_rhs => rw [← tprod_one_sub_odd_mul_expand_two (R := ℤ)]
  ring

private lemma coeff_rescale_neg_one (f : PowerSeries ℤ) (n : ℕ) :
    (rescale (-1) f).coeff n = (-1 : ℤ) ^ n * f.coeff n :=
  PowerSeries.coeff_rescale f (-1) n

private lemma rescale_neg_one_expand {m : ℕ} (hm : m ≠ 0) (f : PowerSeries ℤ) :
    rescale (-1) (PowerSeries.expand m hm f) =
      PowerSeries.expand m hm (rescale ((-1 : ℤ) ^ m) f) := by
  ext n
  rw [coeff_rescale_neg_one]
  by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale,
      pow_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ h,
      PowerSeries.coeff_expand_of_not_dvd m hm _ h, mul_zero]

/-- $2$-dissection of $\varphi(-q)$: $\varphi(-q) = \varphi(q^4) - 2 q \psi(q^8)$. -/
theorem phiNegSeries_eq_expand_four_sub :
    rescale (-1) (ramanujanPhi ℤ) =
      PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) -
        (2 : ℤ) • (PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)) := by
  have h := congrArg (rescale (-1)) (ramanujanPhi_eq_expand_four_add (R := ℤ))
  rw [map_add, rescale_neg_one_expand (NeZero.ne 4), map_nsmul, map_mul, rescale_X,
    rescale_neg_one_expand (NeZero.ne 8)] at h
  norm_num at h
  rw [h, zsmul_eq_mul, Int.cast_ofNat]
  ring

/-- General iterated dilation `expand a (expand b f) = expand (a * b) f`. -/
theorem expand_comp_expand {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : PowerSeries ℤ) :
    PowerSeries.expand a ha (PowerSeries.expand b hb f) =
      PowerSeries.expand (a * b) (mul_ne_zero ha hb) f := by
  ext n
  by_cases h : a * b ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul (p := a * b), mul_assoc, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (a * b) _ _ h]
    by_cases ha' : a ∣ n
    · obtain ⟨r, rfl⟩ := ha'
      rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_expand_of_not_dvd b hb _ fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd a ha _ ha'

/-- Identity $\psi(q)^2 = \varphi(q) \psi(q^2)$. -/
theorem ramanujanPsi_sq_eq_ramanujanPhi_mul_expand_two :
    ramanujanPsi ℤ ^ 2 =
      ramanujanPhi ℤ * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) := by
  have hphi := ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ)
  have hpsi := pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  have hpsi2 := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hpsi
  rw [map_mul, map_pow, expand_comp_expand (NeZero.ne 2) (NeZero.ne 2)] at hpsi2
  set E1 := PowerSeries.pentagonalSeries ℤ
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) E1
  set E4 := PowerSeries.expand 4 (NeZero.ne 4) E1
  have hpsi2' : E2 * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) = E4 ^ 2 := by
    simpa [E2, E4, show (2 : ℕ) * 2 = 4 by norm_num] using hpsi2
  have hsq : E1 ^ 2 * ramanujanPsi ℤ ^ 2 = E2 ^ 4 := by
    calc E1 ^ 2 * ramanujanPsi ℤ ^ 2 = (E1 * ramanujanPsi ℤ) ^ 2 := by ring
      _ = (E2 ^ 2) ^ 2 := by rw [hpsi]
      _ = E2 ^ 4 := by ring
  have hkey : E1 ^ 2 * E2 * ramanujanPsi ℤ ^ 2 =
      E1 ^ 2 * E2 * (ramanujanPhi ℤ * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
    calc E1 ^ 2 * E2 * ramanujanPsi ℤ ^ 2
        = E2 * (E1 ^ 2 * ramanujanPsi ℤ ^ 2) := by ring
      _ = E2 ^ 5 := by rw [hsq]; ring
      _ = ramanujanPhi ℤ * E1 ^ 2 * E4 ^ 2 := hphi.symm
      _ = ramanujanPhi ℤ * E1 ^ 2 * (E2 * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
          rw [← hpsi2']
      _ = E1 ^ 2 * E2 * (ramanujanPhi ℤ * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
          ring
  have hu1 : IsUnit E1 := isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit E2 := isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)
  exact ((hu1.pow 2).mul hu2).mul_left_cancel hkey

private lemma coeff_ramanujanPhi_eq_sum_Icc (B k : ℕ) (hk : k ≤ B) :
    (ramanujanPhi ℤ).coeff k =
      ∑ a ∈ Finset.Icc (-(B : ℤ)) B, if a.natAbs ^ 2 = k then (1 : ℤ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ramanujanPhi]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(B : ℤ)) B := Finset.mem_Icc.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha0
      simp [Int.natAbs_eq_zero.not.mpr ha0]
    · intro habs; exact absurd h0mem habs
  · by_cases hsq : IsSquare k
    · obtain ⟨m, hm⟩ := hsq
      have hm_sq : m ^ 2 = k := by rw [sq]; exact hm.symm
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by rw [← hm_sq, h]; norm_num)
      have hmle : m ≤ B := by
        have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
        omega
      rw [← hm_sq, coeff_ramanujanPhi_sq ℤ hm0]
      have hne : (m : ℤ) ≠ -(m : ℤ) := by omega
      have hmem1 : (m : ℤ) ∈ Finset.Icc (-(B : ℤ)) B := Finset.mem_Icc.mpr (by omega)
      have hmem2 : -(m : ℤ) ∈ Finset.Icc (-(B : ℤ)) B := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.sum_subset (s₁ := {(m : ℤ), -(m : ℤ)})
        (fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption)
        (fun a _ ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hna : a.natAbs ^ 2 ≠ m ^ 2 := fun h ↦ by
            have habs := Nat.pow_left_injective two_ne_zero h
            rcases Int.natAbs_eq a with hpos | hneg <;> omega
          simp [hna]),
        Finset.sum_pair hne]
      simp
    · rw [coeff_ramanujanPhi_eq_zero ℤ hsq]
      symm
      refine Finset.sum_eq_zero (M := ℤ) fun a _ ↦ ?_
      have hna : a.natAbs ^ 2 ≠ k := fun h ↦ hsq ⟨a.natAbs, by rw [← sq]; exact h.symm⟩
      simp [hna]

private lemma coeff_ramanujanPhi_sq_eq_sum_Icc (B n : ℕ) (hn : n ≤ B) :
    (ramanujanPhi ℤ ^ 2).coeff n =
      ∑ p ∈ Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B,
        if p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n then (1 : ℤ) else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  have hterm : ∀ x ∈ Finset.antidiagonal n,
      (ramanujanPhi ℤ).coeff x.1 * (ramanujanPhi ℤ).coeff x.2 =
        ∑ p ∈ Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B,
          if p.1.natAbs ^ 2 = x.1 ∧ p.2.natAbs ^ 2 = x.2 then (1 : ℤ) else 0 := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_ramanujanPhi_eq_sum_Icc B x.1 (by omega),
      coeff_ramanujanPhi_eq_sum_Icc B x.2 (by omega), Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (p.1.natAbs ^ 2, p.2.natAbs ^ 2)]
    · simp
    · intro x _ hx
      simp [show ¬ (p.1.natAbs ^ 2 = x.1 ∧ p.2.natAbs ^ 2 = x.2) from fun h ↦
        hx (Prod.ext h.1.symm h.2.symm)]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr hp) hmem
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero (M := ℤ) fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    simp [show ¬ (p.1.natAbs ^ 2 = x.1 ∧ p.2.natAbs ^ 2 = x.2) from fun h ↦
      hp (by omega)]

private lemma neg_one_pow_natAbs_sq (z : ℤ) : (-1 : ℤ) ^ (z.natAbs ^ 2) = (z.negOnePow : ℤ) := by
  rcases Int.even_or_odd z with hev | hodd
  · have hna : Even (z.natAbs ^ 2) := by
      rw [even_iff_two_dvd]
      rcases hev with ⟨m, hm⟩
      have hz : z = 2 * m := by omega
      have h2 : 2 ∣ z.natAbs := ⟨m.natAbs, by
        have h : (2 * m).natAbs = 2 * m.natAbs := Int.natAbs_mul 2 m
        rwa [← hz] at h⟩
      exact dvd_pow h2 (by norm_num)
    rw [Int.negOnePow_even z hev, Units.val_one, hna.neg_one_pow]
  · have hna : Odd (z.natAbs ^ 2) := by
      rw [← Nat.not_even_iff_odd]
      intro h2
      have hdvd : 2 ∣ z.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp h2)
      have hz2 : (2 : ℤ) ∣ z := Int.natCast_dvd_natCast.mpr hdvd |> Int.dvd_natAbs.mp
      rcases hodd with ⟨m, hm⟩
      obtain ⟨k, hk⟩ := hz2
      omega
    rw [Int.negOnePow_odd z hodd, Units.val_neg, Units.val_one, hna.neg_one_pow]

private lemma coeff_rescale_neg_one_ramanujanPhi_sq_eq_sum_Icc (B n : ℕ) (hn : n ≤ B) :
    (rescale (-1) (ramanujanPhi ℤ) ^ 2).coeff n =
      ∑ p ∈ Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B,
        if p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n then ((p.1 + p.2).negOnePow : ℤ) else 0 := by
  have h1 : ∀ k : ℕ,
      (rescale (-1) (ramanujanPhi ℤ)).coeff k = (-1 : ℤ) ^ k * (ramanujanPhi ℤ).coeff k :=
    fun k ↦ PowerSeries.coeff_rescale _ (-1) k
  rw [sq, PowerSeries.coeff_mul]
  have hterm : ∀ x ∈ Finset.antidiagonal n,
      (rescale (-1) (ramanujanPhi ℤ)).coeff x.1 * (rescale (-1) (ramanujanPhi ℤ)).coeff x.2 =
        (-1 : ℤ) ^ n * ((ramanujanPhi ℤ).coeff x.1 * (ramanujanPhi ℤ).coeff x.2) := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [h1 x.1, h1 x.2, ← hx, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← PowerSeries.coeff_mul, ← sq,
    coeff_ramanujanPhi_sq_eq_sum_Icc B n hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · have hpar : (-1 : ℤ) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) = ((p.1 + p.2).negOnePow : ℤ) := by
      rw [pow_add, neg_one_pow_natAbs_sq p.1, neg_one_pow_natAbs_sq p.2, Int.negOnePow_add,
        Units.val_mul]
    rw [mul_one, ← hp, hpar]
  · rw [mul_zero]

/-- Bilinear squares identity $\varphi(q)^2 + \varphi(-q)^2 = 2 \varphi(q^2)^2$. -/
theorem ramanujanPhi_sq_add_rescale_neg_one :
    ramanujanPhi ℤ ^ 2 + rescale (-1) (ramanujanPhi ℤ) ^ 2 =
      2 * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 := by
  ext n
  rw [map_add, show (2 : PowerSeries ℤ) * PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 =
      (2 : ℤ) • (PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) ^ 2 by
      rw [zsmul_eq_mul]; simp,
    map_smul, smul_eq_mul, coeff_ramanujanPhi_sq_eq_sum_Icc n n le_rfl,
    coeff_rescale_neg_one_ramanujanPhi_sq_eq_sum_Icc n n le_rfl, ← Finset.sum_add_distrib,
    ← map_pow]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPhi_sq_eq_sum_Icc m m le_rfl]
    have hsplit : ∀ p : ℤ × ℤ,
        (if p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m then (1 : ℤ) else 0) +
          (if p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m then ((p.1 + p.2).negOnePow : ℤ) else 0) =
        if p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m ∧ Even (p.1 + p.2) then 2 else 0 := by
      intro p
      by_cases hsum : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m
      · by_cases hev : Even (p.1 + p.2)
        · simp only [hsum, hev, and_self, ↓reduceIte, Int.negOnePow_even _ hev, Units.val_one]
          norm_num
        · simp only [hsum, hev, and_false, ↓reduceIte,
            Int.negOnePow_odd _ (Int.not_even_iff_odd.mp hev), Units.val_neg, Units.val_one]
          norm_num
      · simp [hsum]
    simp_rw [hsplit]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, mul_one]
    have hcard :
        {p ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m) ×ˢ Finset.Icc (-(2 * m : ℤ)) (2 * m) |
            p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m ∧ Even (p.1 + p.2)}.card =
          {q ∈ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m |
            q.1.natAbs ^ 2 + q.2.natAbs ^ 2 = m}.card := by
      refine Finset.card_bij (fun p _ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨_, hsum, ⟨t, ht⟩⟩
        have hsub : p.1 - p.2 = 2 * (t - p.2) := by omega
        have h1 : (p.1 + p.2) / 2 = t := by omega
        have h2 : (p.1 - p.2) / 2 = t - p.2 := by omega
        have hsq_id : (p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2 = 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
        have hp1 : (p.1.natAbs : ℤ) ^ 2 = p.1 ^ 2 := Int.natAbs_sq p.1
        have hp2 : (p.2.natAbs : ℤ) ^ 2 = p.2 ^ 2 := Int.natAbs_sq p.2
        have hsum_int : p.1 ^ 2 + p.2 ^ 2 = 2 * (m : ℤ) := by
          rw [← hp1, ← hp2]; exact_mod_cast hsum
        have huv_sq : t ^ 2 + (t - p.2) ^ 2 = (m : ℤ) := by
          rw [ht, hsub] at hsq_id
          linarith
        have hnat_sq : t.natAbs ^ 2 + (t - p.2).natAbs ^ 2 = m := by
          zify; rw [sq_abs, sq_abs]; exact huv_sq
        have hle1 : t.natAbs ≤ m := by
          have := Nat.le_self_pow (by norm_num : 2 ≠ 0) t.natAbs
          omega
        have hle2 : (t - p.2).natAbs ≤ m := by
          have := Nat.le_self_pow (by norm_num : 2 ≠ 0) (t - p.2).natAbs
          omega
        rw [h1, h2]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hnat_sq⟩ <;> omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        rcases hp₁.2.2 with ⟨t₁, ht₁⟩
        rcases hp₂.2.2 with ⟨t₂, ht₂⟩
        rw [Prod.mk.injEq] at h
        have hsub1 : p₁.1 - p₁.2 = 2 * (t₁ - p₁.2) := by omega
        have hsub2 : p₂.1 - p₂.2 = 2 * (t₂ - p₂.2) := by omega
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
        rcases hq with ⟨_, hsum⟩
        refine ⟨(q.1 + q.2, q.1 - q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hsq_id : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
          have hsum_int : q.1 ^ 2 + q.2 ^ 2 = (m : ℤ) := by
            rw [← Int.natAbs_sq q.1, ← Int.natAbs_sq q.2]; exact_mod_cast hsum
          have hnat_sq : (q.1 + q.2).natAbs ^ 2 + (q.1 - q.2).natAbs ^ 2 = 2 * m := by
            zify; rw [sq_abs, sq_abs]; linarith
          have hle1 : (q.1 + q.2).natAbs ≤ 2 * m := by
            have := Nat.le_self_pow (by norm_num : 2 ≠ 0) (q.1 + q.2).natAbs
            omega
          have hle2 : (q.1 - q.2).natAbs ≤ 2 * m := by
            have := Nat.le_self_pow (by norm_num : 2 ≠ 0) (q.1 - q.2).natAbs
            omega
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hnat_sq, ⟨q.1, by omega⟩⟩ <;> omega
        · ext <;> omega
    push_cast at hcard ⊢
    rw [hcard, mul_comm _ (2 : ℤ)]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hn, mul_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · have hp_int : (p.1 ^ 2 + p.2 ^ 2) = (n : ℤ) := by
        rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]; exact_mod_cast hp
      have hodd : Odd (p.1 + p.2) := by
        have hmod : (n : ℤ) % 2 ≠ 0 := fun h ↦ hn ⟨n / 2, by omega⟩
        rcases Int.even_or_odd p.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
          rcases Int.even_or_odd p.2 with ⟨b, hb⟩ | ⟨b, hb⟩
        · exfalso
          have h1 : (p.1 ^ 2 + p.2 ^ 2) % 2 = 0 := by
            rw [ha, hb, show (a + a) ^ 2 + (b + b) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2) by ring]
            omega
          omega
        · exact ⟨a + b, by omega⟩
        · exact ⟨a + b, by omega⟩
        · exfalso
          have h1 : (p.1 ^ 2 + p.2 ^ 2) % 2 = 0 := by
            rw [ha, hb, show (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 =
              2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1) by ring]
            omega
          omega
      rw [Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one]
      norm_num
    · ring

/-! ### 2. The Auxiliary Parameter $z = q \psi(q^8)/\varphi(q^4)$ -/

/-- Auxiliary power series $z = q \psi(q^8)/\varphi(q^4) \in \mathbb{Z}\llbracket q \rrbracket$. -/
noncomputable def zSeries : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) *
    PowerSeries.invOfUnit (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)) 1

/-- Explicit defining formula for `Papers.arxiv_2207_06712.zSeries`. -/
theorem zSeries_def :
    zSeries = PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) *
      PowerSeries.invOfUnit (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)) 1 := by rfl

/-- Every dilation $\varphi(q^m)$ of Ramanujan's theta series is a unit in
$\mathbb{Z}\llbracket q \rrbracket$. -/
theorem isUnit_expand_ramanujanPhi (m : ℕ) (hm : m ≠ 0) :
    IsUnit (PowerSeries.expand m hm (ramanujanPhi ℤ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

@[simp, grind =]
theorem constantCoeff_zSeries : PowerSeries.constantCoeff zSeries = 0 := by
  simp [zSeries_def]

@[simp, grind =]
theorem coeff_one_zSeries : zSeries.coeff 1 = 1 := by
  rw [zSeries_def, mul_assoc PowerSeries.X, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul']
  simp

/-- Helper: $\varphi(q^4) \cdot z = q \psi(q^8)$. -/
theorem expand_four_phi_mul_zSeries :
    PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * zSeries =
      PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by
  rw [zSeries_def]
  calc PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
        (PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) *
          PowerSeries.invOfUnit (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)) 1)
      = PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) *
          (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
            PowerSeries.invOfUnit (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)) 1) := by
          ring
    _ = PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by
          rw [PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]

/-- $1 - 2z$ relates $\varphi(-q)$ to $\varphi(q^4)$: $\varphi(-q) = \varphi(q^4)(1 - 2z)$. -/
theorem phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z :
    rescale (-1) (ramanujanPhi ℤ) =
      PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (1 - 2 * zSeries) := by
  rw [phiNegSeries_eq_expand_four_sub, mul_sub, mul_one,
    show PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (2 * zSeries) =
      (2 : ℤ) • (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * zSeries) by
      rw [zsmul_eq_mul]; ring,
    expand_four_phi_mul_zSeries]

/-- $\varphi(q) = \varphi(q^4)(1 + 2z)$. -/
theorem phiSeries_eq_expand_four_phi_mul_one_add_two_z :
    ramanujanPhi ℤ =
      PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (1 + 2 * zSeries) := by
  rw [mul_add, mul_one,
    show PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (2 * zSeries) =
      ((2 : ℕ) • (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * zSeries)) by
      rw [nsmul_eq_mul]; ring,
    expand_four_phi_mul_zSeries, ← ramanujanPhi_eq_expand_four_add (R := ℤ)]

/-- $(q^2; q^2)_\infty$-free expression for $x$: $x (1 - 2z)^2 = z$. -/
theorem xSeries_mul_one_sub_two_z_sq :
    xSeries * (1 - 2 * zSeries) ^ 2 = zSeries := by
  set E1 := eulerProd 1 one_ne_zero
  set E2 := eulerProd 2 (NeZero.ne 2)
  set E4 := eulerProd 4 (NeZero.ne 4)
  set E8 := eulerProd 8 (NeZero.ne 8)
  have huE1 : IsUnit E1 := isUnit_eulerProd 1 one_ne_zero
  have huE2 : IsUnit E2 := isUnit_eulerProd 2 (NeZero.ne 2)
  have huE4 : IsUnit E4 := isUnit_eulerProd 4 (NeZero.ne 4)
  have h1 : E1 * PowerSeries.invOfUnit E1 1 = 1 := PowerSeries.mul_invOfUnit E1 1 (by simp [E1])
  have h4 : E4 * PowerSeries.invOfUnit E4 1 = 1 := PowerSeries.mul_invOfUnit E4 1 (by simp [E4])
  have hx_mul : E1 ^ 4 * E4 ^ 2 * xSeries = PowerSeries.X * E2 ^ 2 * E8 ^ 4 := by
    calc E1 ^ 4 * E4 ^ 2 * xSeries
        = PowerSeries.X * E2 ^ 2 * E8 ^ 4 *
            ((E1 * PowerSeries.invOfUnit E1 1) ^ 4 * (E4 * PowerSeries.invOfUnit E4 1) ^ 2) := by
          rw [xSeries_def]; ring
      _ = PowerSeries.X * E2 ^ 2 * E8 ^ 4 := by rw [h1, h4]; ring
  have hpsi_e4 : E4 * PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) = E8 ^ 2 := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_pow, expand_comp_expand (NeZero.ne 4) (NeZero.ne 2)] at h
    simpa [E4, E8, eulerProd_def] using h
  have hphi_neg : rescale (-1) (ramanujanPhi ℤ) * E2 = E1 ^ 2 := phiNegSeries_mul_eulerProd_two
  have hpsi4_sq : PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) ^ 2 =
      PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
        PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      ramanujanPsi_sq_eq_ramanujanPhi_mul_expand_two
    rw [map_pow, map_mul, expand_comp_expand (NeZero.ne 4) (NeZero.ne 2)] at h
    simpa [show (4 : ℕ) * 2 = 8 by norm_num] using h
  set P4 := PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)
  have huP4 : IsUnit P4 := isUnit_expand_ramanujanPhi 4 (NeZero.ne 4)
  have hkey : (E1 ^ 4 * E4 ^ 2 * P4 ^ 2) * (xSeries * (1 - 2 * zSeries) ^ 2) =
      (E1 ^ 4 * E4 ^ 2 * P4 ^ 2) * zSeries := by
    calc (E1 ^ 4 * E4 ^ 2 * P4 ^ 2) * (xSeries * (1 - 2 * zSeries) ^ 2)
        = (P4 * (1 - 2 * zSeries)) ^ 2 * (E1 ^ 4 * E4 ^ 2 * xSeries) := by ring
      _ = rescale (-1) (ramanujanPhi ℤ) ^ 2 * (PowerSeries.X * E2 ^ 2 * E8 ^ 4) := by
          rw [← phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z, hx_mul]
      _ = (rescale (-1) (ramanujanPhi ℤ) * E2) ^ 2 *
            (PowerSeries.X * (E4 * PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) ^ 2) := by
          rw [hpsi_e4]; ring
      _ = (E1 ^ 2) ^ 2 * (PowerSeries.X * E4 ^ 2 *
            PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) ^ 2) := by
          rw [hphi_neg]; ring
      _ = E1 ^ 4 * E4 ^ 2 * (PowerSeries.X * P4 *
            PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)) := by
          rw [hpsi4_sq]; ring
      _ = E1 ^ 4 * E4 ^ 2 * P4 *
            (PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)) := by ring
      _ = E1 ^ 4 * E4 ^ 2 * P4 * (P4 * zSeries) := by rw [expand_four_phi_mul_zSeries]
      _ = (E1 ^ 4 * E4 ^ 2 * P4 ^ 2) * zSeries := by ring
  exact (((huE1.pow 4).mul (huE4.pow 2)).mul (huP4.pow 2)).mul_left_cancel hkey

/-- Bilinear identity $\varphi(q^2)^2 = \varphi(q^4)^2 + 4 q^2 \psi(q^8)^2$. -/
theorem expand_two_phi_sq_eq :
    PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 =
      PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) ^ 2 +
        4 * (PowerSeries.X ^ 2 * PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) ^ 2) := by
  have hsum := ramanujanPhi_sq_add_rescale_neg_one
  conv_lhs at hsum =>
    lhs
    rw [phiSeries_eq_expand_four_phi_mul_one_add_two_z]
  conv_lhs at hsum =>
    rhs
    rw [phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z]
  have hlhs : (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (1 + 2 * zSeries)) ^ 2 +
      (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * (1 - 2 * zSeries)) ^ 2 =
      2 * (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) ^ 2 +
        4 * (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * zSeries) ^ 2) := by
    ring
  rw [hlhs, expand_four_phi_mul_zSeries] at hsum
  have htwo : ∀ a b : PowerSeries ℤ, (2 : PowerSeries ℤ) * a = 2 * b → a = b := fun a b h ↦ by
    ext n
    have hn := congrArg (fun s : PowerSeries ℤ ↦ s.coeff n) h
    rw [two_mul, two_mul, map_add, map_add] at hn
    omega
  refine (htwo _ _ hsum).symm.trans ?_
  ring

/-- Quadratic $z$-dilation identity $z^2 (1 + 4 z(q^2)^2) = z(q^2)$. -/
theorem zSeries_sq_mul_one_add_four_z2_sq :
    zSeries ^ 2 * (1 + 4 * PowerSeries.expand 2 (NeZero.ne 2) zSeries ^ 2) =
      PowerSeries.expand 2 (NeZero.ne 2) zSeries := by
  set P4 := PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)
  set P8 := PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPhi ℤ)
  set psi8 := PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)
  set psi16 := PowerSeries.expand 16 (NeZero.ne 16) (ramanujanPsi ℤ)
  set z2 := PowerSeries.expand 2 (NeZero.ne 2) zSeries
  have huP4 : IsUnit P4 := isUnit_expand_ramanujanPhi 4 (NeZero.ne 4)
  have huP8 : IsUnit P8 := isUnit_expand_ramanujanPhi 8 (NeZero.ne 8)
  have hP4_sq : P4 ^ 2 = P8 ^ 2 + 4 * (PowerSeries.X ^ 4 * psi16 ^ 2) := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) expand_two_phi_sq_eq
    rw [map_pow, map_add, map_pow, map_mul, map_ofNat, map_mul, map_pow, map_pow,
      PowerSeries.expand_X, expand_comp_expand (NeZero.ne 2) (NeZero.ne 2),
      expand_comp_expand (NeZero.ne 2) (NeZero.ne 4),
      expand_comp_expand (NeZero.ne 2) (NeZero.ne 8)] at h
    have hmul1 : (2 : ℕ) * 2 = 4 := by rfl
    have hmul2 : (2 : ℕ) * 4 = 8 := by rfl
    have hmul3 : (2 : ℕ) * 8 = 16 := by rfl
    calc P4 ^ 2 = PowerSeries.expand (2 * 2) (NeZero.ne _) (ramanujanPhi ℤ) ^ 2 := by
            simp only [hmul1, P4]
      _ = PowerSeries.expand (2 * 4) (NeZero.ne _) (ramanujanPhi ℤ) ^ 2 +
            4 * ((PowerSeries.X ^ 2) ^ 2 *
              PowerSeries.expand (2 * 8) (NeZero.ne _) (ramanujanPsi ℤ) ^ 2) := h
      _ = P8 ^ 2 + 4 * (PowerSeries.X ^ 4 * psi16 ^ 2) := by
            simp only [hmul2, hmul3, P8, psi16]; ring
  have hP8_mul_z2 : P8 * z2 = PowerSeries.X ^ 2 * psi16 := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) expand_four_phi_mul_zSeries
    rw [map_mul, map_mul, PowerSeries.expand_X,
      expand_comp_expand (NeZero.ne 2) (NeZero.ne 4),
      expand_comp_expand (NeZero.ne 2) (NeZero.ne 8)] at h
    simpa [P8, z2, psi16, show (2 : ℕ) * 4 = 8 by norm_num,
      show (2 : ℕ) * 8 = 16 by norm_num] using h
  have hpsi8_sq : psi8 ^ 2 = P8 * psi16 := by
    have h := congrArg (PowerSeries.expand 8 (NeZero.ne 8))
      ramanujanPsi_sq_eq_ramanujanPhi_mul_expand_two
    rw [map_pow, map_mul, expand_comp_expand (NeZero.ne 8) (NeZero.ne 2)] at h
    simpa [psi8, P8, psi16, show (8 : ℕ) * 2 = 16 by norm_num] using h
  have hkey : (P4 ^ 2 * P8 ^ 2) * (zSeries ^ 2 * (1 + 4 * z2 ^ 2)) = (P4 ^ 2 * P8 ^ 2) * z2 := by
    calc (P4 ^ 2 * P8 ^ 2) * (zSeries ^ 2 * (1 + 4 * z2 ^ 2))
        = (P4 * zSeries) ^ 2 * (P8 ^ 2 + 4 * (P8 * z2) ^ 2) := by ring
      _ = (PowerSeries.X * psi8) ^ 2 * (P8 ^ 2 + 4 * (PowerSeries.X ^ 2 * psi16) ^ 2) := by
          rw [expand_four_phi_mul_zSeries, hP8_mul_z2]
      _ = (PowerSeries.X * psi8) ^ 2 * P4 ^ 2 := by
          rw [hP4_sq]; ring
      _ = P4 ^ 2 * (PowerSeries.X ^ 2 * psi8 ^ 2) := by ring
      _ = P4 ^ 2 * P8 * (PowerSeries.X ^ 2 * psi16) := by rw [hpsi8_sq]; ring
      _ = P4 ^ 2 * P8 * (P8 * z2) := by rw [hP8_mul_z2]
      _ = (P4 ^ 2 * P8 ^ 2) * z2 := by ring
  exact ((huP4.pow 2).mul (huP8.pow 2)).mul_left_cancel hkey

/-- Product relation $\varphi(q) \varphi(-q) = \varphi(-q^2)^2$. -/
theorem phiSeries_mul_phiNegSeries :
    ramanujanPhi ℤ * rescale (-1) (ramanujanPhi ℤ) =
      PowerSeries.expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) ^ 2 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [expand_two_rescale_neg_one_ramanujanPhi_eq_tprod,
    rescale_neg_one_ramanujanPhi_eq_tprod, ramanujanPhi_eq_tprod]
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
  set E4 := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ)
  have h1 : (∏' n : ℕ, (1 + (X : PowerSeries ℤ) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (4 * n + 2)) :=
    PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd
  have h2 : (∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (4 * n + 2))) * E4 = E2 :=
    PowerSeries.tprod_one_sub_four_add_two_mul_expand_four
  set A := ∏' n : ℕ, (1 + (X : PowerSeries ℤ) ^ (2 * n + 1))
  set B := ∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (2 * n + 1))
  set C := ∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (4 * n + 2))
  calc (A ^ 2 * E2) * (B ^ 2 * E2)
      = (A * B) ^ 2 * E2 ^ 2 := by ring
    _ = C ^ 2 * (C * E4) ^ 2 := by rw [h1, ← h2]
    _ = (C ^ 2 * E4) ^ 2 := by ring

/-- The $U_4$-image of $z^4$: $Y = \frac{z (1 + 4z^2)}{(1 + 2z)^4}$. -/
noncomputable def ySeries : PowerSeries ℤ :=
  zSeries * (1 + 4 * zSeries ^ 2) * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1

/-- Explicit defining formula for `Papers.arxiv_2207_06712.ySeries`. -/
theorem ySeries_def :
    ySeries = zSeries * (1 + 4 * zSeries ^ 2) * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1 :=
  by rfl

@[simp, grind =]
theorem constantCoeff_one_add_two_z :
    PowerSeries.constantCoeff (1 + 2 * zSeries) = 1 := by
  simp [map_add, map_mul, constantCoeff_zSeries]

@[simp, grind =]
theorem constantCoeff_one_sub_two_z :
    PowerSeries.constantCoeff (1 - 2 * zSeries) = 1 := by
  simp [map_sub, map_mul, constantCoeff_zSeries]

@[simp, grind =]
theorem constantCoeff_one_add_four_z_sq :
    PowerSeries.constantCoeff (1 + 4 * zSeries ^ 2) = 1 := by
  simp [map_add, map_mul, map_pow, constantCoeff_zSeries]

@[simp, grind =]
theorem constantCoeff_one_sub_sixteen_z_pow_four :
    PowerSeries.constantCoeff (1 - 16 * zSeries ^ 4) = 1 := by
  simp [map_sub, map_mul, map_pow, constantCoeff_zSeries]

@[simp, grind =]
theorem constantCoeff_ySeries : PowerSeries.constantCoeff ySeries = 0 := by
  simp [ySeries_def]

/-- Polynomial identity $(1 + 2z)^4 (1 - 16 Y) = (1 - 2z)^4$. -/
theorem one_add_two_z_pow_four_mul_one_sub_sixteen_y :
    (1 + 2 * zSeries) ^ 4 * (1 - 16 * ySeries) = (1 - 2 * zSeries) ^ 4 := by
  set U := (1 + 2 * zSeries) ^ 4
  have hinv : U * PowerSeries.invOfUnit U 1 = 1 :=
    PowerSeries.mul_invOfUnit U 1 (by simp [U])
  calc (1 + 2 * zSeries) ^ 4 * (1 - 16 * ySeries)
      = U - 16 * (zSeries * (1 + 4 * zSeries ^ 2)) * (U * PowerSeries.invOfUnit U 1) := by
          rw [ySeries_def]; ring
    _ = U - 16 * (zSeries * (1 + 4 * zSeries ^ 2)) := by rw [hinv, mul_one]
    _ = (1 - 2 * zSeries) ^ 4 := by dsimp [U]; ring

/-- Quartic dilation identity $z^4 = \mathrm{expand}\,4\,Y$. -/
theorem zSeries_pow_four_eq_expand_four_ySeries :
    zSeries ^ 4 = PowerSeries.expand 4 (NeZero.ne 4) ySeries := by
  set z2 := PowerSeries.expand 2 (NeZero.ne 2) zSeries
  set z4 := PowerSeries.expand 4 (NeZero.ne 4) zSeries
  have hz2_expand : PowerSeries.expand 2 (NeZero.ne 2) z2 = z4 := by
    simpa [z2, z4, show (2 : ℕ) * 2 = 4 by norm_num] using
      expand_comp_expand (NeZero.ne 2) (NeZero.ne 2) zSeries
  have hz2_sq : z2 ^ 2 * (1 + 4 * z4 ^ 2) = z4 := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) zSeries_sq_mul_one_add_four_z2_sq
    rw [map_mul, map_pow, map_add, map_one, map_mul, map_ofNat, map_pow, hz2_expand] at h
    exact h
  have h1 : zSeries ^ 4 * (1 + 4 * z2 ^ 2) ^ 2 = z2 ^ 2 := by
    calc zSeries ^ 4 * (1 + 4 * z2 ^ 2) ^ 2
        = (zSeries ^ 2 * (1 + 4 * z2 ^ 2)) ^ 2 := by ring
      _ = z2 ^ 2 := by rw [zSeries_sq_mul_one_add_four_z2_sq]
  have hA : (1 + 4 * z2 ^ 2) * (1 + 4 * z4 ^ 2) = (1 + 2 * z4) ^ 2 := by
    calc (1 + 4 * z2 ^ 2) * (1 + 4 * z4 ^ 2)
        = (1 + 4 * z4 ^ 2) + 4 * (z2 ^ 2 * (1 + 4 * z4 ^ 2)) := by ring
      _ = (1 + 4 * z4 ^ 2) + 4 * z4 := by rw [hz2_sq]
      _ = (1 + 2 * z4) ^ 2 := by ring
  have hrel : zSeries ^ 4 * (1 + 2 * z4) ^ 4 = z4 * (1 + 4 * z4 ^ 2) := by
    calc zSeries ^ 4 * (1 + 2 * z4) ^ 4
        = zSeries ^ 4 * ((1 + 2 * z4) ^ 2) ^ 2 := by ring
      _ = zSeries ^ 4 * ((1 + 4 * z2 ^ 2) * (1 + 4 * z4 ^ 2)) ^ 2 := by rw [← hA]
      _ = (zSeries ^ 4 * (1 + 4 * z2 ^ 2) ^ 2) * (1 + 4 * z4 ^ 2) ^ 2 := by ring
      _ = z2 ^ 2 * (1 + 4 * z4 ^ 2) ^ 2 := by rw [h1]
      _ = (z2 ^ 2 * (1 + 4 * z4 ^ 2)) * (1 + 4 * z4 ^ 2) := by ring
      _ = z4 * (1 + 4 * z4 ^ 2) := by rw [hz2_sq]
  have hu : IsUnit ((1 + 2 * z4) ^ 4) := by
    have hz4cc : PowerSeries.constantCoeff z4 = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 4 * 0 by norm_num,
        PowerSeries.coeff_expand_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_zSeries]
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_add, map_one, map_mul, hz4cc]
    simp
  have hexp_inv : (1 + 2 * z4) ^ 4 *
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1) = 1 := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      (PowerSeries.mul_invOfUnit ((1 + 2 * zSeries) ^ 4) 1 (by simp))
    rw [map_mul, map_one, map_pow, map_add, map_one, map_mul, map_ofNat] at h
    exact h
  have hmul : (1 + 2 * z4) ^ 4 * zSeries ^ 4 =
      (1 + 2 * z4) ^ 4 * PowerSeries.expand 4 (NeZero.ne 4) ySeries := by
    calc (1 + 2 * z4) ^ 4 * zSeries ^ 4
        = zSeries ^ 4 * (1 + 2 * z4) ^ 4 := by ring
      _ = z4 * (1 + 4 * z4 ^ 2) := hrel
      _ = z4 * (1 + 4 * z4 ^ 2) * ((1 + 2 * z4) ^ 4 *
            PowerSeries.expand 4 (NeZero.ne 4)
              (PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1)) := by
          rw [hexp_inv, mul_one]
      _ = (1 + 2 * z4) ^ 4 * (z4 * (1 + 4 * z4 ^ 2) *
            PowerSeries.expand 4 (NeZero.ne 4)
              (PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1)) := by ring
      _ = (1 + 2 * z4) ^ 4 * PowerSeries.expand 4 (NeZero.ne 4) ySeries := by
          rw [ySeries_def, map_mul, map_mul, map_add, map_one, map_mul, map_ofNat, map_pow]
  exact hu.mul_left_cancel hmul

/-- Dilation compatibility $(1 - 16 z^4) = \mathrm{expand}\,4\,(1 - 16 Y)$. -/
theorem one_sub_sixteen_z_pow_four_eq_expand_four :
    1 - 16 * zSeries ^ 4 = PowerSeries.expand 4 (NeZero.ne 4) (1 - 16 * ySeries) := by
  rw [zSeries_pow_four_eq_expand_four_ySeries, map_sub, map_one, map_mul, map_ofNat]

/-- Factorization $(1 - 2z)(1 + 2z)(1 + 4z^2) = 1 - 16 z^4$. -/
theorem one_sub_two_z_mul_one_add_two_z_mul_one_add_four_z_sq :
    (1 - 2 * zSeries) * (1 + 2 * zSeries) * (1 + 4 * zSeries ^ 2) = 1 - 16 * zSeries ^ 4 := by
  ring

end Papers.arxiv_2207_06712
