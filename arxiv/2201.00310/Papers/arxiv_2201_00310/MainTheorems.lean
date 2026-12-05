module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2201_00310.Curve
public import Papers.arxiv_2201_00310.DescentLemmas
public import Papers.arxiv_2201_00310.ModCounts
public import Papers.arxiv_2201_00310.ReductionRank
public import Papers.arxiv_2201_00310.TorsionOrders

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.NormNum

/-!
# Main Theorems for `C_m : y^2 = x^3 - m^2 x + p^2 q^2`

This module combines the reduction, torsion-order, and 2-descent results under standard Lean
axioms to prove the main theorems of `arXiv:2201.00310v1`:

* Torsion triviality (`AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point = ⊥`) via
  the point-count restrictions in `ModCounts` and Cauchy's theorem combined with the absence of
  points of orders `2`, `3`, `5`, and `7` in `TorsionOrders`.
* Linear independence of `pointA` and `pointB` in `(familyCurveRat m p q).toAffine.Point` via
  2-descent parity contradiction in `E(ℚ) / 2 E(ℚ)` and `two_nsmul_ne_zero_of_ne_zero`.
* Mordell-Weil rank `≥ 2` (`2 ≤ Module.finrank ℤ (familyCurveRat m p q).toAffine.Point`) via
  Cremona's quotient theorem (`cremona_quotient_two_nsmul`) and the order-4 subgroup
  `{0, [A_m], [B_m], [A_m] + [B_m]}` (and independently via linear independence of `A_m, B_m`).
* Joint hypothesis satisfiability and concrete instantiations on Table 1 witnesses
  `(m, p, q) = (2, 3, 7)`, `(2, 3, 5)`, and `(66, 5, 7)`.

## Main declarations

* `torsion_familyCurveRat_eq_bot`, `torsion_familyCurveRat_eq_bot_nat`
* `pointA_pointB_linearIndependent_eq_of_odd`, `pointA_pointB_linearIndependent_of_odd`
* `pointA_pointB_linearIndependent_eq`, `pointA_pointB_linearIndependent`
* `two_le_finrank_familyCurveRat`, `two_le_finrank_familyCurveRat_of_odd`
* `familyCurve_torsion_trivial_and_rank_ge_two`,
  `familyCurve_torsion_trivial_and_rank_ge_two_nat`
* `table1_witness_2_3_7`, `table1_witness_2_3_5`, `table1_witness_66_5_7`

## Source correspondence

* Theorem `\ref{thm1}` (`main.tex`, Sections 3, 4, and 5): `torsion_familyCurveRat_eq_bot`,
  `familyCurve_torsion_trivial_and_rank_ge_two`,
  `familyCurve_torsion_trivial_and_rank_ge_two_nat`.
* Linear independence theorem (`main.tex`, Section 5):
  `pointA_pointB_linearIndependent_eq_of_odd`, `pointA_pointB_linearIndependent_of_odd`,
  `pointA_pointB_linearIndependent_eq`, `pointA_pointB_linearIndependent`.
* Rank `≥ 2` conclusion (`main.tex`, Section 5): `two_le_finrank_familyCurveRat`,
  `two_le_finrank_familyCurveRat_of_odd`.
* Table 1 (`main.tex`, Section 5): `table1_witness_2_3_7`, `table1_witness_2_3_5`,
  `table1_witness_66_5_7`.
-/

public section

namespace Papers.arxiv_2201_00310

section TorsionTriviality

private lemma torsion_card_ne_zero (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ≠ 0 := by
  by_cases hp5 : p = 5
  · by_cases hq7 : q = 7
    · have hmem := card_torsion_mem_of_five_seven m hp5 hq7
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · have hmem := card_torsion_mem_of_five_ne_seven m hp5 hq hq7
      rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  · by_cases hq5 : q = 5
    · rw [familyCurveRat_comm]
      by_cases hp7 : p = 7
      · have hmem := card_torsion_mem_of_five_seven m hq5 hp7
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      · have hmem := card_torsion_mem_of_five_ne_seven m hq5 hp hp7
        rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · have hmem := card_torsion_mem_of_ne_five m hp hq hp5 hq5
      rcases hmem with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- For distinct primes `p ≠ q` neither dividing `m` with `¬ (4 : ℤ) ∣ m` and `m % 64 = 2`, the
rational torsion subgroup of `familyCurveRat m p q` is trivial. -/
theorem torsion_familyCurveRat_eq_bot {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m) :
    AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point = ⊥ := by
  let T := AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point
  have hcard0 : Nat.card T ≠ 0 := torsion_card_ne_zero m hp hq
  by_cases hcard1 : Nat.card T = 1
  · have _ : Subsingleton T :=
      (Nat.card_eq_one_iff_exists.mp hcard1).elim fun a ha ↦
        ⟨fun x y ↦ (ha x).trans (ha y).symm⟩
    exact (AddSubgroup.eq_bot_iff_forall T).mpr fun P hP ↦
      congrArg Subtype.val (Subsingleton.elim (⟨P, hP⟩ : T) 0)
  · exfalso
    let r : ℕ := (Nat.card T).minFac
    have hr : r.Prime := Nat.minFac_prime hcard1
    have hdvd : r ∣ Nat.card T := Nat.minFac_dvd _
    have _ : Fact r.Prime := ⟨hr⟩
    have _ : Finite T := Nat.finite_of_card_ne_zero hcard0
    obtain ⟨P, hP_ord⟩ := exists_prime_addOrderOf_dvd_card' r hdvd
    have hP_coe : addOrderOf (P : (familyCurveRat m p q).toAffine.Point) = r := by
      simpa using (AddSubgroup.addOrderOf_coe P).trans hP_ord
    have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
    have hp2 : p ≠ 2 := by rintro rfl; exact hpm hm2
    have hq2 : q ≠ 2 := by rintro rfl; exact hqm hm2
    have hr_mem : r ∈ ({2, 3, 5, 7} : Set ℕ) := prime_dvd_card_torsion_mem m hp hq hr hdvd
    rcases hr_mem with h2 | h3 | h5 | h7
    · rw [h2] at hP_coe
      exact no_point_order_two hm4 hp hq hp2 hq2 hpq P.1 hP_coe
    · rw [h3] at hP_coe
      exact no_point_order_three_of_mod_64 hm64 hp hq hpm hqm P.1 hP_coe
    · rw [h5] at hP_coe
      exact no_point_order_five_of_mod_64 hm64 hp hq hp2 hq2 P.1 hP_coe
    · rw [h7] at hP_coe
      exact no_point_order_seven_of_mod_64 hm64 hp hq hp2 hq2 P.1 hP_coe

/-- Natural-number companion to `torsion_familyCurveRat_eq_bot`: for `m : ℕ` with `m % 64 = 2`,
both `0 < m` and `¬ 4 ∣ m` hold automatically, and the rational torsion subgroup is trivial. -/
theorem torsion_familyCurveRat_eq_bot_nat {m p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) :
    AddCommGroup.torsion (familyCurveRat (m : ℤ) p q).toAffine.Point = ⊥ := by
  have hm4 : ¬ (4 : ℤ) ∣ (m : ℤ) := by omega
  have hm64' : (m : ℤ) % 64 = 2 := by omega
  have hpm' : ¬ (p : ℤ) ∣ (m : ℤ) := mt Int.natCast_dvd_natCast.mp hpm
  have hqm' : ¬ (q : ℤ) ∣ (m : ℤ) := mt Int.natCast_dvd_natCast.mp hqm
  exact torsion_familyCurveRat_eq_bot hm4 hm64' hp hq hpq hpm' hqm'

end TorsionTriviality

section LinearIndependence

private lemma mk_zsmul_even {G : Type*} [AddCommGroup G] {c : ℤ} (hc : c % 2 = 0) (P : G) :
    (QuotientAddGroup.mk (c • P) : G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  refine ⟨(c / 2) • P, ?_⟩
  rw [nsmulAddMonoidHom_apply, ← natCast_zsmul, ← smul_assoc, smul_eq_mul]
  congr 1
  omega

private lemma mk_zsmul_odd {G : Type*} [AddCommGroup G] {c : ℤ} (hc : c % 2 = 1) (P : G) :
    (QuotientAddGroup.mk (c • P) : G ⧸ (nsmulAddMonoidHom (α := G) 2).range) =
      QuotientAddGroup.mk P := by
  have hsplit : c • P = ((c - 1) • P) + P := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, add_zsmul, one_zsmul]
  rw [hsplit, QuotientAddGroup.mk_add, mk_zsmul_even (by omega), zero_add]

/-- Linear independence equation for `pointA` and `pointB` under odd distinct primes `p ≠ q`,
`¬ (4 : ℤ) ∣ m`, and `m % 64 = 2`. -/
theorem pointA_pointB_linearIndependent_eq_of_odd {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    ∀ a b : ℤ,
      a • pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero) +
        b • pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero) = 0 →
      a = 0 ∧ b = 0 := by
  let A := pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
    (Int.natCast_ne_zero.mpr hq.ne_zero)
  let B := pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
    (Int.natCast_ne_zero.mpr hq.ne_zero)
  suffices h : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = n →
      a • A + b • B = 0 → a = 0 ∧ b = 0 from
    fun a b hab ↦ h (a.natAbs + b.natAbs) a b rfl hab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn hab
    by_cases hn0 : n = 0
    · omega
    · have hmk :
          (QuotientAddGroup.mk (a • A) : (familyCurveRat m p q).toAffine.Point ⧸
            (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range) +
            QuotientAddGroup.mk (b • B) = 0 := by
        rw [← QuotientAddGroup.mk_add, hab, QuotientAddGroup.mk_zero]
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · have hlt : (a / 2).natAbs + (b / 2).natAbs < n := by omega
        have hP2 : 2 • ((a / 2) • A + (b / 2) • B) = 0 := by
          rw [two_nsmul, add_add_add_comm, ← two_zsmul, ← two_zsmul,
            ← mul_zsmul, ← mul_zsmul,
            show (2 : ℤ) * (a / 2) = a by omega,
            show (2 : ℤ) * (b / 2) = b by omega]
          exact hab
        have hP0 : (a / 2) • A + (b / 2) • B = 0 := by
          by_contra hne
          exact two_nsmul_ne_zero_of_ne_zero hm4 hp hq hp2 hq2 hpq hne hP2
        obtain ⟨ha', hb'⟩ := ih ((a / 2).natAbs + (b / 2).natAbs) hlt (a / 2) (b / 2) rfl hP0
        omega
      · rw [mk_zsmul_even ha, mk_zsmul_odd hb, zero_add] at hmk
        exact absurd hmk (mk_pointB_ne_zero (by omega) hp hq)
      · rw [mk_zsmul_odd ha, mk_zsmul_even hb, add_zero] at hmk
        exact absurd hmk (mk_pointA_ne_zero hm64 hp hq hp2 hq2)
      · rw [mk_zsmul_odd ha, mk_zsmul_odd hb, ← QuotientAddGroup.mk_add] at hmk
        exact absurd hmk (mk_pointA_add_pointB_ne_zero (by omega) hp hq hp2 hq2)

/-- Linear independence of `![pointA, pointB]` in `familyCurveRat m p q` over `ℤ` for odd
distinct primes `p ≠ q` with `¬ (4 : ℤ) ∣ m` and `m % 64 = 2`. -/
theorem pointA_pointB_linearIndependent_of_odd {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    LinearIndependent ℤ
      ![pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero),
        pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  obtain ⟨h0, h1⟩ :=
    pointA_pointB_linearIndependent_eq_of_odd hm4 hm64 hp hq hp2 hq2 hpq (g 0) (g 1) hg
  intro i
  exact Fin.cases h0 (fun j ↦ Subsingleton.elim j 0 ▸ h1) i

/-- Linear independence equation for `pointA` and `pointB` under distinct primes `p ≠ q`,
`¬ (4 : ℤ) ∣ m`, `m % 64 = 2`, `¬ (p : ℤ) ∣ m`, and `¬ (q : ℤ) ∣ m`. -/
theorem pointA_pointB_linearIndependent_eq {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m) :
    ∀ a b : ℤ,
      a • pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero) +
        b • pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero) = 0 →
      a = 0 ∧ b = 0 := by
  have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpm hm2
  have hq2 : q ≠ 2 := by rintro rfl; exact hqm hm2
  exact pointA_pointB_linearIndependent_eq_of_odd hm4 hm64 hp hq hp2 hq2 hpq

/-- Linear independence of `![pointA, pointB]` in `familyCurveRat m p q` over `ℤ` for distinct
primes `p ≠ q`, `¬ (4 : ℤ) ∣ m`, `m % 64 = 2`, `¬ (p : ℤ) ∣ m`, and `¬ (q : ℤ) ∣ m`. -/
theorem pointA_pointB_linearIndependent {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m) :
    LinearIndependent ℤ
      ![pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero),
        pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero)] := by
  have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpm hm2
  have hq2 : q ≠ 2 := by rintro rfl; exact hqm hm2
  exact pointA_pointB_linearIndependent_of_odd hm4 hm64 hp hq hp2 hq2 hpq

end LinearIndependence

section RankTwoAndMainTheorem

/-- Rank `≥ 2` for `familyCurveRat m p q` via Cremona's quotient theorem and the order-4
subgroup `{0, [A_m], [B_m], [A_m] + [B_m]}` in `C_m(ℚ) / 2 C_m(ℚ)`. -/
theorem two_le_finrank_familyCurveRat {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m) :
    2 ≤ Module.finrank ℤ (familyCurveRat m p q).toAffine.Point := by
  have _ : (familyCurveRat m p q).IsElliptic := isElliptic_familyCurveRat_of_prime m hp hq
  have htor : AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point = ⊥ :=
    torsion_familyCurveRat_eq_bot hm4 hm64 hp hq hpq hpm hqm
  have hcrem := (cremona_quotient_two_nsmul (familyCurveRat m p q) htor).2.1
  have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpm hm2
  have hq2 : q ≠ 2 := by rintro rfl; exact hqm hm2
  obtain ⟨_, _, _, _, _, _, _, hcard4⟩ :=
    subgroup_order_four_quotient_two_nsmul hm64 hp hq hp2 hq2
  let Q := (familyCurveRat m p q).toAffine.Point ⧸
    (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range
  let qA : Q := QuotientAddGroup.mk
    (pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
      (Int.natCast_ne_zero.mpr hq.ne_zero))
  let qB : Q := QuotientAddGroup.mk
    (pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
      (Int.natCast_ne_zero.mpr hq.ne_zero))
  have hdvd : Nat.card (AddSubgroup.closure ({qA, qB} : Set Q)) ∣ Nat.card Q :=
    AddSubgroup.card_addSubgroup_dvd_card (AddSubgroup.closure ({qA, qB} : Set Q))
  rw [hcard4, hcrem, show (4 : ℕ) = 2 ^ 2 by decide] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd

/-- Rank `≥ 2` for `familyCurveRat m p q` deduced directly from linear independence of `pointA`
and `pointB` and Mordell-Weil finite generation, requiring only that `p` and `q` are distinct
odd primes. -/
theorem two_le_finrank_familyCurveRat_of_odd {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    2 ≤ Module.finrank ℤ (familyCurveRat m p q).toAffine.Point := by
  have _ : (familyCurveRat m p q).IsElliptic := isElliptic_familyCurveRat_of_prime m hp hq
  have _ : AddGroup.FG (familyCurveRat m p q).toAffine.Point :=
    mordellWeil_fg_of_numberField (familyCurveRat m p q)
  have _ : Module.Finite ℤ (familyCurveRat m p q).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hli := pointA_pointB_linearIndependent_of_odd hm4 hm64 hp hq hp2 hq2 hpq
  simpa using hli.fintype_card_le_finrank

/-- For distinct primes `p ≠ q` neither dividing `m` with `¬ (4 : ℤ) ∣ m` and `m % 64 = 2`,
`familyCurveRat m p q` is an elliptic curve over `ℚ` with trivial rational torsion and
Mordell-Weil rank at least `2`. -/
theorem familyCurve_torsion_trivial_and_rank_ge_two {m : ℤ} {p q : ℕ}
    (hm4 : ¬ (4 : ℤ) ∣ m) (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m) :
    (familyCurveRat m p q).IsElliptic ∧
      AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point = ⊥ ∧
      2 ≤ Module.finrank ℤ (familyCurveRat m p q).toAffine.Point :=
  ⟨isElliptic_familyCurveRat_of_prime m hp hq,
   torsion_familyCurveRat_eq_bot hm4 hm64 hp hq hpq hpm hqm,
   two_le_finrank_familyCurveRat hm4 hm64 hp hq hpq hpm hqm⟩

/-- Natural-number companion to `familyCurve_torsion_trivial_and_rank_ge_two`: for `m : ℕ` with
`m % 64 = 2`, `0 < m` and `¬ 4 ∣ m` follow automatically. -/
theorem familyCurve_torsion_trivial_and_rank_ge_two_nat {m p q : ℕ}
    (hm64 : m % 64 = 2) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) :
    (familyCurveRat (m : ℤ) p q).IsElliptic ∧
      AddCommGroup.torsion (familyCurveRat (m : ℤ) p q).toAffine.Point = ⊥ ∧
      2 ≤ Module.finrank ℤ (familyCurveRat (m : ℤ) p q).toAffine.Point := by
  have hm4 : ¬ (4 : ℤ) ∣ (m : ℤ) := by omega
  have hm64' : (m : ℤ) % 64 = 2 := by omega
  have hpm' : ¬ (p : ℤ) ∣ (m : ℤ) := mt Int.natCast_dvd_natCast.mp hpm
  have hqm' : ¬ (q : ℤ) ∣ (m : ℤ) := mt Int.natCast_dvd_natCast.mp hqm
  exact familyCurve_torsion_trivial_and_rank_ge_two hm4 hm64' hp hq hpq hpm' hqm'

end RankTwoAndMainTheorem

section TableOneWitnesses

/-- Concrete witness `(m, p, q) = (2, 3, 7)` (`pq = 21`, `p, q ≠ 5`): joint hypothesis
satisfiability, ellipticity, trivial torsion, rank `≥ 2`, and linear independence of `pointA` and
`pointB`. -/
theorem table1_witness_2_3_7 :
    (familyCurveRat 2 3 7).IsElliptic ∧
      AddCommGroup.torsion (familyCurveRat 2 3 7).toAffine.Point = ⊥ ∧
      2 ≤ Module.finrank ℤ (familyCurveRat 2 3 7).toAffine.Point ∧
      LinearIndependent ℤ
        ![pointA 2 3 7 (by decide) (by decide), pointB 2 3 7 (by decide) (by decide)] := by
  have hm4 : ¬ (4 : ℤ) ∣ 2 := by decide
  have hm64 : (2 : ℤ) % 64 = 2 := by decide
  have hp : Nat.Prime 3 := by decide
  have hq : Nat.Prime 7 := by decide
  have hpq : (3 : ℕ) ≠ 7 := by decide
  have hpm : ¬ (3 : ℤ) ∣ 2 := by decide
  have hqm : ¬ (7 : ℤ) ∣ 2 := by decide
  obtain ⟨hE, htor, hrk⟩ :=
    familyCurve_torsion_trivial_and_rank_ge_two hm4 hm64 hp hq hpq hpm hqm
  exact ⟨hE, htor, hrk, pointA_pointB_linearIndependent hm4 hm64 hp hq hpq hpm hqm⟩

/-- Concrete witness `(m, p, q) = (2, 3, 5)` (`pq = 15`, `q = 5`): joint hypothesis
satisfiability, ellipticity, trivial torsion, rank `≥ 2`, and linear independence of `pointA` and
`pointB`. -/
theorem table1_witness_2_3_5 :
    (familyCurveRat 2 3 5).IsElliptic ∧
      AddCommGroup.torsion (familyCurveRat 2 3 5).toAffine.Point = ⊥ ∧
      2 ≤ Module.finrank ℤ (familyCurveRat 2 3 5).toAffine.Point ∧
      LinearIndependent ℤ
        ![pointA 2 3 5 (by decide) (by decide), pointB 2 3 5 (by decide) (by decide)] := by
  have hm4 : ¬ (4 : ℤ) ∣ 2 := by decide
  have hm64 : (2 : ℤ) % 64 = 2 := by decide
  have hp : Nat.Prime 3 := by decide
  have hq : Nat.Prime 5 := by decide
  have hpq : (3 : ℕ) ≠ 5 := by decide
  have hpm : ¬ (3 : ℤ) ∣ 2 := by decide
  have hqm : ¬ (5 : ℤ) ∣ 2 := by decide
  obtain ⟨hE, htor, hrk⟩ :=
    familyCurve_torsion_trivial_and_rank_ge_two hm4 hm64 hp hq hpq hpm hqm
  exact ⟨hE, htor, hrk, pointA_pointB_linearIndependent hm4 hm64 hp hq hpq hpm hqm⟩

/-- Concrete witness `(m, p, q) = (66, 5, 7)` (`pq = 35`, `p = 5, q = 7` with `3 ∣ m`): joint
hypothesis satisfiability, ellipticity, trivial torsion, rank `≥ 2`, and linear independence of
`pointA` and `pointB`. -/
theorem table1_witness_66_5_7 :
    (familyCurveRat 66 5 7).IsElliptic ∧
      AddCommGroup.torsion (familyCurveRat 66 5 7).toAffine.Point = ⊥ ∧
      2 ≤ Module.finrank ℤ (familyCurveRat 66 5 7).toAffine.Point ∧
      LinearIndependent ℤ
        ![pointA 66 5 7 (by decide) (by decide), pointB 66 5 7 (by decide) (by decide)] := by
  have hm4 : ¬ (4 : ℤ) ∣ 66 := by decide
  have hm64 : (66 : ℤ) % 64 = 2 := by decide
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 7 := by decide
  have hpq : (5 : ℕ) ≠ 7 := by decide
  have hpm : ¬ (5 : ℤ) ∣ 66 := by decide
  have hqm : ¬ (7 : ℤ) ∣ 66 := by decide
  obtain ⟨hE, htor, hrk⟩ :=
    familyCurve_torsion_trivial_and_rank_ge_two hm4 hm64 hp hq hpq hpm hqm
  exact ⟨hE, htor, hrk, pointA_pointB_linearIndependent hm4 hm64 hp hq hpq hpm hqm⟩

end TableOneWitnesses

end Papers.arxiv_2201_00310
