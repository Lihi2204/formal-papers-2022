module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On unit-weighted zero-sum constants of $\mathbb Z_n$", arXiv:2203.02665v2,
   https://arxiv.org/abs/2203.02665v2. Original paper copyright © 2022 Santanu Mondal, Krishnendu
   Paul, Shameek Paul, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Papers.arxiv_2203_02665.UnitWeightedConstants

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Characterization of $C$-Extremal Sequences for $U(2^r)$ (`arXiv:2203.02665`, Section 6)

This module formalizes the $C$-extremal characterization and supporting divisibility lemmas from
Section 6 of Santanu Mondal, Krishnendu Paul, and Shameek Paul, *On unit-weighted zero-sum
constants of $\mathbb Z_n$* (`arXiv:2203.02665`), under standard Lean axioms.

## Main declarations

- **Even-unit and scaled $2^s$-layer zero-sum lemmas (Lemma 6.5)**:
  `isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two`,
  `isWeightedZeroSum_unitPowSet_one_of_even_layer_pow_two`.
- **Prime-divisibility lifting and its converse (Lemma 6.7)**:
  `isWeightedZeroSum_unitPowSet_one_of_prime_dvd`, `isWeightedZeroSum_div_of_dvd_val`.
- **Recursive characterization of $C$-extremal sequences in $\mathbb Z_{2^r}$ (Theorem 6.8)**:
  `isCExtremal_pow_two_iff`.
- **Explicit classification for $\mathbb Z_8$**:
  `isCExtremal_eight_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 6 (lines 485–543):
- Lemma 6.5 (`\label{even}`, lines 487–489):
  `isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two`, together with the scaled $2^s$-layer
  corollary `isWeightedZeroSum_unitPowSet_one_of_even_layer_pow_two`.
- Lemma 6.7 (`\label{b}`, lines 520–522):
  `isWeightedZeroSum_unitPowSet_one_of_prime_dvd` (and its converse
  `isWeightedZeroSum_div_of_dvd_val`).
- Theorem 6.8 (lines 524–540): `isCExtremal_pow_two_iff` (both directions proved directly).
- $\mathbb Z_8$ example (line 542): `isCExtremal_eight_iff`.
-/

public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

section Helpers

private lemma two_pow_ne_zero (r : ℕ) : (2 ^ r : ℕ) ≠ 0 :=
  pow_ne_zero r (by decide)

private lemma two_dvd_two_pow {r : ℕ} (hr : 1 ≤ r) : 2 ∣ 2 ^ r :=
  dvd_pow_self 2 (by omega)

private lemma isUnit_iff_not_two_dvd_val {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    IsUnit x ↔ ¬ 2 ∣ x.val := by
  have : NeZero (2 ^ r) := ⟨two_pow_ne_zero r⟩
  have h1 : IsUnit x ↔ Nat.Coprime x.val (2 ^ r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.isUnit_iff_coprime x.val (2 ^ r)
  rw [h1, Nat.coprime_pow_right_iff (by omega : 0 < r), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two]

private lemma isUnit_iff_odd_val {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    IsUnit x ↔ Odd x.val := by
  rw [isUnit_iff_not_two_dvd_val hr, ← even_iff_two_dvd, Nat.not_even_iff_odd]

private lemma not_isUnit_iff_two_dvd_val {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    ¬ IsUnit x ↔ 2 ∣ x.val := by
  rw [isUnit_iff_not_two_dvd_val hr, not_not]

private lemma two_dvd_val_iff_two_dvd {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    2 ∣ x.val ↔ (2 : ZMod (2 ^ r)) ∣ x :=
  ZMod.dvd_val_iff_prime_dvd (two_pow_ne_zero r) (two_dvd_two_pow hr) x

private lemma not_two_dvd_one {r : ℕ} (hr : 1 ≤ r) : ¬ (2 : ZMod (2 ^ r)) ∣ (1 : ZMod (2 ^ r)) := by
  rw [← two_dvd_val_iff_two_dvd hr]
  have hlt : 1 < 2 ^ r := one_lt_pow₀ (by omega) (by omega)
  have hval : (1 : ZMod (2 ^ r)).val = 1 := by
    have : NeZero (2 ^ r) := ⟨two_pow_ne_zero r⟩
    have : Fact (1 < 2 ^ r) := ⟨hlt⟩
    exact ZMod.val_one (2 ^ r)
  rw [hval]
  omega

private lemma isUnit_neg_one_sub_of_two_dvd {r : ℕ} (hr : 1 ≤ r) {y : ZMod (2 ^ r)}
    (hy : (2 : ZMod (2 ^ r)) ∣ y) : IsUnit (-1 - y) := by
  rw [isUnit_iff_not_two_dvd_val hr, two_dvd_val_iff_two_dvd hr]
  intro hsub
  have hneg1 : (2 : ZMod (2 ^ r)) ∣ (-1 : ZMod (2 ^ r)) := by
    have hsum : (-1 - y) + y = (-1 : ZMod (2 ^ r)) := by ring
    rw [← hsum]
    exact dvd_add hsub hy
  exact not_two_dvd_one hr (dvd_neg.mp hneg1)

private lemma even_sum_pair_cancel {R : Type*} [CommRing R] {t : ℕ} (f : Fin (2 * t) → R)
    (hpair : ∀ q : Fin t, f ⟨2 * q.1, by omega⟩ + f ⟨2 * q.1 + 1, by omega⟩ = 0) :
    ∑ m : Fin (2 * t), f m = 0 := by
  induction t with
  | zero => exact Fin.sum_univ_zero _
  | succ t ih =>
    have heq : 2 * (t + 1) = 2 * t + 2 := by omega
    refine (Fintype.sum_equiv (finCongr heq) _
      (fun m : Fin (2 * t + 2) ↦ f (m.cast heq.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have h1 := ih (fun m ↦ f ⟨m.1, by omega⟩) (fun q ↦ hpair ⟨q.1, by omega⟩)
    have hleft :
        ∑ i : Fin (2 * t), f ((Fin.castAdd 2 i).cast heq.symm) =
          ∑ m : Fin (2 * t), f ⟨m.1, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hleft, h1, zero_add]
    exact hpair ⟨t, Nat.lt_succ_self t⟩

private lemma sum_eq_zero_of_even_units_finset {R α : Type*} [CommRing R] [Finite α]
    {Y : Finset α} (hY : Even Y.card) (u : Y → Rˣ) :
    ∃ a : Y → Rˣ, ∑ j : Y, (a j : R) * (u j : R) = 0 := by
  classical
  have instF : Fintype α := Fintype.ofFinite α
  rcases hY with ⟨t, ht⟩
  have hcard : Fintype.card Y = 2 * t := by rw [Fintype.card_coe, ht, two_mul]
  let eqv : Y ≃ Fin (2 * t) := Fintype.equivFinOfCardEq hcard
  let a : Y → Rˣ := fun j ↦
    if hm : (eqv j).1 % 2 = 0 then
      u (eqv.symm ⟨(eqv j).1 + 1, by have := (eqv j).2; omega⟩)
    else
      -(u (eqv.symm ⟨(eqv j).1 - 1, by have := (eqv j).2; omega⟩))
  refine ⟨a, ?_⟩
  rw [← Equiv.sum_comp eqv.symm]
  refine even_sum_pair_cancel _ fun q ↦ ?_
  let j0 := eqv.symm ⟨2 * q.1, by omega⟩
  let j1 := eqv.symm ⟨2 * q.1 + 1, by omega⟩
  have hj0_eq : (eqv j0).1 = 2 * q.1 := by simp [j0]
  have hj1_eq : (eqv j1).1 = 2 * q.1 + 1 := by simp [j1]
  have ha0 : a j0 = u j1 := by
    dsimp only [a]
    simp only [hj0_eq, Nat.mul_mod_right, ↓reduceDIte]
    rfl
  have ha1 : a j1 = -(u j0) := by
    dsimp only [a]
    have hmod : (2 * q.1 + 1) % 2 ≠ 0 := by omega
    have hsub : 2 * q.1 + 1 - 1 = 2 * q.1 := by omega
    simp only [hj1_eq, hmod, ↓reduceDIte, hsub]
    rfl
  rw [ha0, ha1]
  push_cast
  ring

private lemma weightedConsecZeroSum_unitPowSet_one_pow_two (k : ℕ) :
    Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) (ZMod.unitPowSet (2 ^ k) 1) =
      2 ^ k := by
  rw [weightedConsecZeroSum_unitPowSet_one (two_pow_ne_zero k),
    ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
    mul_one]

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length, ?_, ?_⟩
  · exact List.infix_iff_prefix_suffix.mpr
      ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
  · rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

private lemma not_isWeightedZeroSum_of_unique_odd {r : ℕ} (hr : 1 ≤ r)
    {W : List (ZMod (2 ^ r))} {i₀ : Fin W.length}
    (hodd : Odd W[i₀].val) (heven : ∀ j : Fin W.length, j ≠ i₀ → 2 ∣ W[j].val) :
    ¬ W.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  rintro ⟨a, ha, hzero⟩
  have hunit_a : IsUnit (a i₀) := ZMod.unitPowSet_subset_isUnit (2 ^ r) 1 (ha i₀)
  have hunit_w : IsUnit W[i₀] := (isUnit_iff_odd_val hr W[i₀]).mpr hodd
  have hunit_prod : IsUnit (a i₀ * W[i₀]) := hunit_a.mul hunit_w
  have hdvd_rest :
      (2 : ZMod (2 ^ r)) ∣ ∑ j ∈ Finset.univ.erase i₀, a j • W[j] := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hdvd_w : (2 : ZMod (2 ^ r)) ∣ W[j] :=
      (two_dvd_val_iff_two_dvd hr W[j]).mp (heven j hjne)
    rw [smul_eq_mul]
    exact dvd_mul_of_dvd_right hdvd_w (a j)
  have hsplit : a i₀ * W[i₀] + ∑ j ∈ Finset.univ.erase i₀, a j • W[j] = 0 := by
    simpa [smul_eq_mul] using (Finset.add_sum_erase Finset.univ (fun j ↦ a j • W[j])
      (Finset.mem_univ i₀)).trans hzero
  have hdvd_prod : (2 : ZMod (2 ^ r)) ∣ a i₀ * W[i₀] := by
    have heq : a i₀ * W[i₀] = -(∑ j ∈ Finset.univ.erase i₀, a j • W[j]) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    exact dvd_neg.mpr hdvd_rest
  exact not_two_dvd_one hr (dvd_trans hdvd_prod hunit_prod.dvd)

private lemma zmod8_odd_iff (x : ZMod 8) :
    Odd x.val ↔ ∃ a : (ZMod 8)ˣ, x = (a : ZMod 8) := by
  have h := isUnit_iff_odd_val (r := 3) (by omega) x
  simpa [IsUnit, eq_comm] using h.symm

private lemma zmod8_two_mul_unit_iff (x : ZMod 8) :
    (2 ∣ x.val ∧ Odd ((x.val / 2 : ℕ) : ZMod 4).val) ↔
      ∃ a : (ZMod 8)ˣ, x = 2 * (a : ZMod 8) := by
  constructor
  · rintro ⟨h2, hodd⟩
    have hxlt : x.val < 8 := x.val_lt
    have hdiv_lt : x.val / 2 < 4 := by omega
    have hval4 : ((x.val / 2 : ℕ) : ZMod 4).val = x.val / 2 :=
      ZMod.val_natCast_of_lt hdiv_lt
    rw [hval4] at hodd
    rcases hodd with ⟨k, hk⟩
    have hcases : x.val = 2 ∨ x.val = 6 := by omega
    rcases hcases with hx2 | hx6
    · refine ⟨1, ?_⟩
      apply ZMod.val_injective
      rw [hx2]; rfl
    · have hu3 : IsUnit (3 : ZMod 8) :=
        (isUnit_iff_odd_val (r := 3) (by omega) (3 : ZMod 8)).mpr ⟨1, by decide⟩
      refine ⟨hu3.unit, ?_⟩
      apply ZMod.val_injective
      rw [hx6, IsUnit.unit_spec]
      rfl
  · rintro ⟨a, rfl⟩
    have ha_odd : Odd (a : ZMod 8).val :=
      (isUnit_iff_odd_val (r := 3) (by omega) (a : ZMod 8)).mp a.isUnit
    have halt : (a : ZMod 8).val < 8 := (a : ZMod 8).val_lt
    have hval : (2 * (a : ZMod 8)).val = (2 * (a : ZMod 8).val) % 8 := by
      have hcast : 2 * (a : ZMod 8) = ((2 * (a : ZMod 8).val : ℕ) : ZMod 8) := by
        simp [Nat.cast_mul]
      rw [hcast, ZMod.val_natCast]
    rcases ha_odd with ⟨k, hk⟩
    have hcases : (a : ZMod 8).val = 1 ∨ (a : ZMod 8).val = 3 ∨
        (a : ZMod 8).val = 5 ∨ (a : ZMod 8).val = 7 := by omega
    rcases hcases with h | h | h | h
    · rw [hval, h]; exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · rw [hval, h]; exact ⟨⟨3, rfl⟩, ⟨1, rfl⟩⟩
    · rw [hval, h]; exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · rw [hval, h]; exact ⟨⟨3, rfl⟩, ⟨1, rfl⟩⟩

private lemma zmod8_four_mul_unit_iff (x : ZMod 8) :
    (2 ∣ x.val ∧ 2 ∣ ((x.val / 2 : ℕ) : ZMod 4).val ∧
      Odd ((((x.val / 2 : ℕ) : ZMod 4).val / 2 : ℕ) : ZMod 2).val) ↔
      ∃ a : (ZMod 8)ˣ, x = 4 * (a : ZMod 8) := by
  constructor
  · rintro ⟨h2, h4, hodd⟩
    have hxlt : x.val < 8 := x.val_lt
    have hval4 : ((x.val / 2 : ℕ) : ZMod 4).val = x.val / 2 :=
      ZMod.val_natCast_of_lt (by omega)
    rw [hval4] at h4 hodd
    have hval2 : ((x.val / 2 / 2 : ℕ) : ZMod 2).val = x.val / 2 / 2 :=
      ZMod.val_natCast_of_lt (by omega)
    rw [hval2] at hodd
    rcases hodd with ⟨k, hk⟩
    have hx4 : x.val = 4 := by omega
    refine ⟨1, ?_⟩
    apply ZMod.val_injective
    rw [hx4]; rfl
  · rintro ⟨a, rfl⟩
    have ha_odd : Odd (a : ZMod 8).val :=
      (isUnit_iff_odd_val (r := 3) (by omega) (a : ZMod 8)).mp a.isUnit
    have halt : (a : ZMod 8).val < 8 := (a : ZMod 8).val_lt
    have hval : (4 * (a : ZMod 8)).val = (4 * (a : ZMod 8).val) % 8 := by
      have hcast : 4 * (a : ZMod 8) = ((4 * (a : ZMod 8).val : ℕ) : ZMod 8) := by
        simp [Nat.cast_mul]
      rw [hcast, ZMod.val_natCast]
    rcases ha_odd with ⟨k, hk⟩
    have h4val : (4 * (a : ZMod 8)).val = 4 := by rw [hval]; omega
    rw [h4val]
    exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

end Helpers

/-! ### 1. Even-Unit and Scaled $2^s$-Layer Zero-Sum Criteria -/

section EvenUnits

/-- If a sequence `S` in `ZMod (2 ^ r)` has a non-zero even number of units, then `S` is a
`U(2 ^ r)`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two {r : ℕ}
    {S : List (ZMod (2 ^ r))}
    (hne : (Finset.univ.filter fun j : Fin S.length ↦ IsUnit S[j]).Nonempty)
    (heven : Even (Finset.univ.filter fun j : Fin S.length ↦ IsUnit S[j]).card) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨fun _ ↦ 1, fun _ ↦ ZMod.one_mem_unitPowSet 1 1, ?_⟩
    have : Subsingleton (ZMod (2 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  · set U : Finset (Fin S.length) := Finset.univ.filter fun j : Fin S.length ↦ IsUnit S[j]
    rcases heven with ⟨k, hk⟩
    have hpos : 0 < U.card := Finset.card_pos.mpr hne
    have hk1 : 1 ≤ k := by omega
    set t := k - 1
    have hUcard : Fintype.card U = 2 * t + 2 := by
      rw [Fintype.card_coe]; omega
    let eqv : U ≃ Fin (2 * t + 2) := Fintype.equivFinOfCardEq hUcard
    let j0_sub : U := eqv.symm ⟨0, by omega⟩
    let j1_sub : U := eqv.symm ⟨1, by omega⟩
    let j0 : Fin S.length := j0_sub.1
    let j1 : Fin S.length := j1_sub.1
    have hj01 : j0 ≠ j1 := by
      intro h
      have hsub : j0_sub = j1_sub := Subtype.ext h
      have hfin : (⟨0, by omega⟩ : Fin (2 * t + 2)) = ⟨1, by omega⟩ := eqv.symm.injective hsub
      exact Nat.zero_ne_one (congrArg Fin.val hfin)
    have hu0_is : IsUnit S[j0] := (Finset.mem_filter.mp j0_sub.2).2
    have hu1_is : IsUnit S[j1] := (Finset.mem_filter.mp j1_sub.2).2
    let u0 : (ZMod (2 ^ r))ˣ := hu0_is.unit
    let u1 : (ZMod (2 ^ r))ˣ := hu1_is.unit
    let U' : Finset (Fin S.length) := U \ {j0, j1}
    have hpair_sub : ({j0, j1} : Finset (Fin S.length)) ⊆ U := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact j0_sub.2
      · exact j1_sub.2
    have hU'_even : Even U'.card := by
      have hcard_sdiff : U'.card = U.card - ({j0, j1} : Finset (Fin S.length)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub]
      have hcard_pair : ({j0, j1} : Finset (Fin S.length)).card = 2 :=
        Finset.card_pair hj01
      refine ⟨t, ?_⟩
      omega
    let u_rest : U' → (ZMod (2 ^ r))ˣ := fun j ↦
      ((Finset.mem_filter.mp (Finset.sdiff_subset j.2)).2).unit
    obtain ⟨a_rest, ha_rest⟩ := sum_eq_zero_of_even_units_finset hU'_even u_rest
    let y : ZMod (2 ^ r) := ∑ j ∈ Finset.univ \ U, S[j]
    have hy_dvd : (2 : ZMod (2 ^ r)) ∣ y := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hjnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
      have hnotu : ¬ IsUnit S[j] := by
        intro hu
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu⟩)
      exact (two_dvd_val_iff_two_dvd hr S[j]).mp ((not_isUnit_iff_two_dvd_val hr S[j]).mp hnotu)
    have hv_is : IsUnit (-1 - y) := isUnit_neg_one_sub_of_two_dvd hr hy_dvd
    let v : (ZMod (2 ^ r))ˣ := hv_is.unit
    classical
    let w : Fin S.length → (ZMod (2 ^ r))ˣ := fun j ↦
      if j = j0 then u0⁻¹
      else if j = j1 then v * u1⁻¹
      else if hj : j ∈ U' then a_rest ⟨j, hj⟩
      else 1
    refine ⟨fun j ↦ (w j : ZMod (2 ^ r)), fun j ↦ ⟨w j, pow_one _⟩, ?_⟩
    have hsplit1 :
        ∑ j : Fin S.length, (w j : ZMod (2 ^ r)) • S[j] =
          (∑ j ∈ Finset.univ \ U, (w j : ZMod (2 ^ r)) • S[j]) +
            ∑ j ∈ U, (w j : ZMod (2 ^ r)) • S[j] :=
      (Finset.sum_sdiff (Finset.subset_univ U)).symm
    have hcomp_sum : ∑ j ∈ Finset.univ \ U, (w j : ZMod (2 ^ r)) • S[j] = y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
      have hne0 : j ≠ j0 := fun h ↦ hjnot (h ▸ j0_sub.2)
      have hne1 : j ≠ j1 := fun h ↦ hjnot (h ▸ j1_sub.2)
      have hnotU' : j ∉ U' := fun h ↦ hjnot (Finset.sdiff_subset h)
      simp [w, hne0, hne1, hnotU']
    have hsplit2 :
        ∑ j ∈ U, (w j : ZMod (2 ^ r)) • S[j] =
          (∑ j ∈ U', (w j : ZMod (2 ^ r)) • S[j]) +
            ∑ j ∈ ({j0, j1} : Finset (Fin S.length)), (w j : ZMod (2 ^ r)) • S[j] :=
      (Finset.sum_sdiff hpair_sub).symm
    have hU'_sum : ∑ j ∈ U', (w j : ZMod (2 ^ r)) • S[j] = 0 := by
      have heq : ∑ j ∈ U', (w j : ZMod (2 ^ r)) • S[j] =
          ∑ j : U', (a_rest j : ZMod (2 ^ r)) * (u_rest j : ZMod (2 ^ r)) := by
        rw [← Finset.sum_coe_sort U']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjnotp : j.1 ∉ ({j0, j1} : Finset (Fin S.length)) := (Finset.mem_sdiff.mp j.2).2
        have hne0 : j.1 ≠ j0 := fun h ↦ hjnotp (by simp [h])
        have hne1 : j.1 ≠ j1 := fun h ↦ hjnotp (by simp [h])
        simp only [w, hne0, hne1, j.2, ↓reduceIte, ↓reduceDIte, smul_eq_mul, u_rest,
          IsUnit.unit_spec]
      exact heq.trans ha_rest
    have hpair_sum :
        ∑ j ∈ ({j0, j1} : Finset (Fin S.length)), (w j : ZMod (2 ^ r)) • S[j] = -y := by
      rw [Finset.sum_pair hj01]
      have hw0 : (w j0 : ZMod (2 ^ r)) • S[j0] = 1 := by
        simp only [w, ↓reduceIte, smul_eq_mul]
        rw [← hu0_is.unit_spec]
        exact u0.inv_mul
      have hw1 : (w j1 : ZMod (2 ^ r)) • S[j1] = -1 - y := by
        simp only [w, hj01.symm, ↓reduceIte, smul_eq_mul, Units.val_mul]
        rw [← hu1_is.unit_spec, mul_assoc, u1.inv_mul, mul_one]
        exact hv_is.unit_spec
      rw [hw0, hw1]
      ring
    rw [hsplit1, hcomp_sum, hsplit2, hU'_sum, hpair_sum]
    ring

/-- **Scaled $2^s$-layer zero-sum lemma**: if `s < r`, every term `x ∈ S` over `ZMod (2 ^ r)`
satisfies `2 ^ s ∣ x.val`, and the set of indices whose exact $2$-adic valuation is `s`
(`2 ^ s ∣ S[j].val ∧ ¬ 2 ^ (s + 1) ∣ S[j].val`) is nonempty and has even cardinality, then `S`
is `U(2 ^ r)`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_one_of_even_layer_pow_two {r s : ℕ} (hs : s < r)
    {S : List (ZMod (2 ^ r))} (hdiv : ∀ x ∈ S, 2 ^ s ∣ x.val)
    (hne : (Finset.univ.filter fun j : Fin S.length ↦
      2 ^ s ∣ S[j].val ∧ ¬ 2 ^ (s + 1) ∣ S[j].val).Nonempty)
    (heven : Even (Finset.univ.filter fun j : Fin S.length ↦
      2 ^ s ∣ S[j].val ∧ ¬ 2 ^ (s + 1) ∣ S[j].val).card) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  classical
  have hpow_dvd : 2 ^ s ∣ 2 ^ r := pow_dvd_pow 2 hs.le
  have hpow_div : 2 ^ r / 2 ^ s = 2 ^ (r - s) := Nat.pow_div hs.le (by omega)
  have hrs : 1 ≤ r - s := by omega
  let f : ZMod (2 ^ r) → ZMod (2 ^ (r - s)) := fun x ↦ ((x.val / 2 ^ s : ℕ) : ZMod (2 ^ (r - s)))
  let S' : List (ZMod (2 ^ (r - s))) := S.map f
  have hlen : S'.length = S.length := List.length_map f
  have hunit_iff : ∀ j : Fin S.length,
      IsUnit S'[j.cast hlen.symm] ↔ 2 ^ s ∣ S[j].val ∧ ¬ 2 ^ (s + 1) ∣ S[j].val := by
    intro j
    have hjs : 2 ^ s ∣ S[j].val := hdiv S[j] (List.getElem_mem j.2)
    have hlt : S[j].val / 2 ^ s < 2 ^ (r - s) := by
      have hxj : S[j].val < 2 ^ r := S[j].val_lt
      have hmul : 2 ^ s * 2 ^ (r - s) = 2 ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hs.le]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr (by rwa [mul_comm, hmul])
    have hget : S'[j.cast hlen.symm] = ((S[j].val / 2 ^ s : ℕ) : ZMod (2 ^ (r - s))) := by
      simp [S', f]
    rw [hget, isUnit_iff_not_two_dvd_val hrs, ZMod.val_natCast_of_lt hlt]
    constructor
    · intro hnot2
      refine ⟨hjs, fun hdvd2 ↦ hnot2 ?_⟩
      rw [pow_succ, ← Nat.mul_div_cancel' hjs] at hdvd2
      exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos s)).mp hdvd2
    · rintro ⟨_, hnot⟩ h2
      apply hnot
      rw [pow_succ, ← Nat.mul_div_cancel' hjs]
      exact Nat.mul_dvd_mul_left (2 ^ s) h2
  have hcard_eq :
      (Finset.univ.filter fun j : Fin S'.length ↦ IsUnit S'[j]).card =
        (Finset.univ.filter fun j : Fin S.length ↦
          2 ^ s ∣ S[j].val ∧ ¬ 2 ^ (s + 1) ∣ S[j].val).card := by
    refine Finset.card_nbij' (fun j ↦ j.cast hlen) (fun j ↦ j.cast hlen.symm)
      ?_ ?_ (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hunit_iff (j.cast hlen)).mp (by simpa using hj)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hunit_iff j).mpr hj
  have hS'_ne : (Finset.univ.filter fun j : Fin S'.length ↦ IsUnit S'[j]).Nonempty :=
    Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr hne)
  have hS'_even : Even (Finset.univ.filter fun j : Fin S'.length ↦ IsUnit S'[j]).card :=
    hcard_eq ▸ heven
  have hS'_wzs : S'.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ (r - s)) 1) :=
    isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two hS'_ne hS'_even
  refine ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val (two_pow_ne_zero r) hpow_dvd hdiv ?_
  have htr : ∀ (m : ℕ) (hm : m = 2 ^ (r - s)),
      S'.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ (r - s)) 1) →
      (S.map fun x ↦ ((x.val / 2 ^ s : ℕ) : ZMod m)).IsWeightedZeroSum (ZMod.unitPowSet m 1) := by
    rintro m rfl h
    exact h
  exact htr (2 ^ r / 2 ^ s) hpow_div hS'_wzs

end EvenUnits

/-! ### 2. Prime-Divisibility Lifting and Its Converse -/

section PrimeDivisibility

/-- Let `p` be a prime divisor of `n` and `S` a sequence in `ZMod n` all of whose terms are
divisible by `p`. If the divided sequence in `ZMod (n / p)` is `U(n / p)`-weighted zero-sum, then
`S` is `U(n)`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_one_of_prime_dvd {n p : ℕ} (hp : p ∈ n.primeFactors)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, p ∣ x.val)
    (hS' : (S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
      (ZMod.unitPowSet (n / p) 1)) :
    S.IsWeightedZeroSum (ZMod.unitPowSet n 1) :=
  ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp) hdiv hS'

/-- If `n ≠ 0`, `p ∣ n`, every term `x ∈ S` satisfies `p ∣ x.val`, and `S` is `U(n)`-weighted
zero-sum, then the divided sequence in `ZMod (n / p)` is `U(n / p)`-weighted zero-sum. -/
theorem isWeightedZeroSum_div_of_dvd_val {n p : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, p ∣ x.val)
    (hS : S.IsWeightedZeroSum (ZMod.unitPowSet n 1)) :
    (S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
      (ZMod.unitPowSet (n / p) 1) := by
  have : NeZero n := ⟨hn⟩
  have hp0 : p ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hdvd))
  set n' := n / p
  have hn'dvd : n' ∣ n := Nat.div_dvd_of_dvd hdvd
  have hpn' : p * n' = n := Nat.mul_div_cancel' hdvd
  rcases hS with ⟨a, ha, hzero⟩
  let f : ZMod n → ZMod n' := fun x ↦ ((x.val / p : ℕ) : ZMod n')
  have hlens : (S.map f).length = S.length := List.length_map f
  refine ⟨fun i ↦ ZMod.castHom hn'dvd (ZMod n') (a (i.cast hlens)),
    fun i ↦ ZMod.castHom_mem_unitPowSet hn'dvd (ha _), ?_⟩
  let M : ℕ := ∑ i : Fin S.length, (a i).val * (S[i].val / p)
  have hsum_eq : p * M = ∑ i : Fin S.length, (a i).val * S[i].val := by
    dsimp only [M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : p ∣ S[i].val := hdiv S[i] (List.getElem_mem _)
    calc
      p * ((a i).val * (S[i].val / p)) = (a i).val * (p * (S[i].val / p)) := by ring
      _ = (a i).val * S[i].val := by rw [Nat.mul_div_cancel' hpi]
  have hcast_n : ((p * M : ℕ) : ZMod n) = 0 := by
    rw [hsum_eq]
    simpa only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using hzero
  have hdvd_mul : p * n' ∣ p * M := hpn'.symm ▸ (ZMod.natCast_eq_zero_iff _ n).mp hcast_n
  have hdvd' : n' ∣ M := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp0)).mp hdvd_mul
  have hzero' : (M : ZMod n') = 0 := (ZMod.natCast_eq_zero_iff M n').mpr hdvd'
  have ha_cast : ∀ i : Fin S.length,
      ZMod.castHom hn'dvd (ZMod n') (a i) = ((a i).val : ZMod n') := by
    intro i
    conv_lhs => rw [← ZMod.natCast_zmod_val (a i)]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hn'dvd]
  refine (Fintype.sum_equiv (finCongr hlens) _
    (fun i : Fin S.length ↦ ZMod.castHom hn'dvd (ZMod n') (a i) * f S[i]) fun i ↦ by
      simp [f, smul_eq_mul]).trans ?_
  calc
    ∑ i : Fin S.length, ZMod.castHom hn'dvd (ZMod n') (a i) * f S[i]
        = (M : ZMod n') := by
          dsimp only [M, f]
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ha_cast i]
    _ = 0 := hzero'

end PrimeDivisibility

/-! ### 3. Characterization of $C$-Extremal Sequences for $U(2^r)$ -/

section CExtremalCharacterization

private lemma hasWeightedConsecZeroSum_of_halve {r : ℕ} (hr : 1 ≤ r)
    {T : List (ZMod (2 ^ r))} (hdiv : ∀ x ∈ T, 2 ∣ x.val)
    (hT' : (T.map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))).HasWeightedConsecZeroSum
      (ZMod.unitPowSet (2 ^ (r - 1)) 1)) :
    T.HasWeightedConsecZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  have h2mem : 2 ∈ (2 ^ r).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_two_pow hr, two_pow_ne_zero r⟩
  have hdiv2 : 2 ^ r / 2 = 2 ^ (r - 1) := by
    simpa [pow_one] using Nat.pow_div hr (by omega : 0 < 2)
  rcases hT' with ⟨W', hW'ne, hW'inf, hW'wzs⟩
  obtain ⟨W, hWinf, hWmap⟩ := exists_infix_of_infix_map _ hW'inf
  have hWne : W ≠ [] := fun h ↦ hW'ne (by simp [← hWmap, h])
  have hWdiv : ∀ x ∈ W, 2 ∣ x.val := fun x hx ↦ hdiv x (hWinf.subset hx)
  refine ⟨W, hWne, hWinf, isWeightedZeroSum_unitPowSet_one_of_prime_dvd h2mem hWdiv ?_⟩
  have htr : ∀ (m : ℕ) (hm : m = 2 ^ (r - 1)),
      (W.map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))).IsWeightedZeroSum
        (ZMod.unitPowSet (2 ^ (r - 1)) 1) →
      (W.map fun x ↦ ((x.val / 2 : ℕ) : ZMod m)).IsWeightedZeroSum (ZMod.unitPowSet m 1) := by
    rintro m rfl h
    exact h
  exact htr (2 ^ r / 2) hdiv2 (hWmap ▸ hW'wzs)

private lemma hasWeightedConsecZeroSum_halve_of_even {r : ℕ} (hr : 1 ≤ r)
    {T : List (ZMod (2 ^ r))} (hdiv : ∀ x ∈ T, 2 ∣ x.val)
    (hT : T.HasWeightedConsecZeroSum (ZMod.unitPowSet (2 ^ r) 1)) :
    (T.map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))).HasWeightedConsecZeroSum
      (ZMod.unitPowSet (2 ^ (r - 1)) 1) := by
  have hdiv2 : 2 ^ r / 2 = 2 ^ (r - 1) := by
    simpa [pow_one] using Nat.pow_div hr (by omega : 0 < 2)
  rcases hT with ⟨W, hWne, hWinf, hWwzs⟩
  have hWdiv : ∀ x ∈ W, 2 ∣ x.val := fun x hx ↦ hdiv x (hWinf.subset hx)
  have hW' := isWeightedZeroSum_div_of_dvd_val (two_pow_ne_zero r) (two_dvd_two_pow hr) hWdiv hWwzs
  refine ⟨W.map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1))), by simpa using hWne,
    hWinf.map _, ?_⟩
  have htr : ∀ (m : ℕ) (hm : m = 2 ^ (r - 1)),
      (W.map fun x ↦ ((x.val / 2 : ℕ) : ZMod m)).IsWeightedZeroSum (ZMod.unitPowSet m 1) →
      (W.map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))).IsWeightedZeroSum
        (ZMod.unitPowSet (2 ^ (r - 1)) 1) := by
    rintro m rfl h
    exact h
  exact htr (2 ^ r / 2) hdiv2 hW'

/-- For `r ≥ 1` and a sequence `S` of length `2 ^ r - 1` in `ZMod (2 ^ r)`, `S` is `C`-extremal
for `U(2 ^ r)` if and only if every term except the middle term at index `2 ^ (r - 1) - 1` is even,
the middle term is odd, and the two halved halves `S₁'` and `S₂'` in `ZMod (2 ^ (r - 1))` are
`C`-extremal for `U(2 ^ (r - 1))`. -/
theorem isCExtremal_pow_two_iff {r : ℕ} (hr : 1 ≤ r) {S : List (ZMod (2 ^ r))}
    (hS : S.length = 2 ^ r - 1) :
    IsCExtremal (2 ^ r) (ZMod.unitPowSet (2 ^ r) 1) S ↔
      (∀ i : Fin S.length, i.1 ≠ 2 ^ (r - 1) - 1 → 2 ∣ S[i].val) ∧
      Odd (S[2 ^ (r - 1) - 1]'(by
        have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
        have : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
        omega)).val ∧
      IsCExtremal (2 ^ (r - 1)) (ZMod.unitPowSet (2 ^ (r - 1)) 1)
        ((S.take (2 ^ (r - 1) - 1)).map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))) ∧
      IsCExtremal (2 ^ (r - 1)) (ZMod.unitPowSet (2 ^ (r - 1)) 1)
        ((S.drop (2 ^ (r - 1))).map fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))) := by
  have h1le : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  set m : ℕ := 2 ^ (r - 1) - 1
  have hm : m < S.length := by omega
  have hm1 : m + 1 = 2 ^ (r - 1) := by omega
  set halve : ZMod (2 ^ r) → ZMod (2 ^ (r - 1)) :=
    fun x ↦ ((x.val / 2 : ℕ) : ZMod (2 ^ (r - 1)))
  set S₁ : List (ZMod (2 ^ r)) := S.take m
  set S₂ : List (ZMod (2 ^ r)) := S.drop (2 ^ (r - 1))
  have hS₁_len : S₁.length = 2 ^ (r - 1) - 1 := List.length_take_of_le (by omega)
  have hS₂_len : S₂.length = 2 ^ (r - 1) - 1 := by simp only [S₂, List.length_drop]; omega
  have hS_split : S₁ ++ [S[m]'hm] ++ S₂ = S := by
    have hdrop : S[m]'hm :: S₂ = S.drop m := by
      simp only [S₂, ← hm1]
      exact (List.drop_eq_getElem_cons hm).symm
    rw [List.append_assoc]
    simp [S₁, hdrop]
  have halves_even (hall : ∀ i : Fin S.length, i.1 ≠ m → 2 ∣ S[i].val) :
      (∀ x ∈ S₁, 2 ∣ x.val) ∧ (∀ x ∈ S₂, 2 ∣ x.val) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      have htlt : t < m := by rw [hS₁_len] at ht; exact ht
      have hget : S₁[t]'ht = S[t]'(by omega) := List.getElem_take
      rw [hget]
      exact hall ⟨t, by omega⟩ (by dsimp; omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      have htlt : t < 2 ^ (r - 1) - 1 := by rwa [hS₂_len] at ht
      have hget : S₂[t]'ht = S[2 ^ (r - 1) + t]'(by omega) := List.getElem_drop
      rw [hget]
      exact hall ⟨2 ^ (r - 1) + t, by omega⟩ (by dsimp; omega)
  constructor
  · intro hC
    have hno : ¬ S.HasWeightedConsecZeroSum (ZMod.unitPowSet (2 ^ r) 1) := hC.2
    have hatmost1 : ∀ i j : Fin S.length, Odd S[i].val → Odd S[j].val → i = j := by
      suffices hlt : ∀ i j : Fin S.length, i < j → Odd S[i].val → Odd S[j].val → False by
        intro i j hi hj
        rcases lt_trichotomy i j with h | h | h
        · exact (hlt i j h hi hj).elim
        · exact h
        · exact (hlt j i h hj hi).elim
      intro i j hij hi hj
      classical
      let J : Finset (Fin S.length) :=
        Finset.univ.filter fun k : Fin S.length ↦ i.1 < k.1 ∧ Odd S[k].val
      have hJne : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hj⟩⟩
      let j' : Fin S.length := J.min' hJne
      have hj'_mem : j' ∈ J := Finset.min'_mem J hJne
      have hj'_gt : i.1 < j'.1 := (Finset.mem_filter.mp hj'_mem).2.1
      have hj'_odd : Odd S[j'].val := (Finset.mem_filter.mp hj'_mem).2.2
      have hmid_even : ∀ k : Fin S.length, i.1 < k.1 → k.1 < j'.1 → ¬ Odd S[k].val := by
        intro k hki hkj hkodd
        have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkodd⟩
        have hle : j' ≤ k := Finset.min'_le J k hkJ
        exact Nat.not_lt_of_ge hle hkj
      let T : List (ZMod (2 ^ r)) := (S.drop i.1).take (j'.1 + 1 - i.1)
      have hTlen : T.length = j'.1 + 1 - i.1 := by
        simp only [T, List.length_take, List.length_drop]
        omega
      have hTne : T ≠ [] := List.length_pos_iff.mp (by omega)
      have hTinf : T <:+: S :=
        List.infix_iff_prefix_suffix.mpr ⟨S.drop i.1, List.take_prefix _ _, List.drop_suffix _ _⟩
      let t0 : Fin T.length := ⟨0, by omega⟩
      let t1 : Fin T.length := ⟨j'.1 - i.1, by omega⟩
      have ht01 : t0 ≠ t1 := by
        intro h
        have := congrArg Fin.val h
        dsimp only [t0, t1] at this
        omega
      have hU_eq : (Finset.univ.filter fun t : Fin T.length ↦ IsUnit T[t]) = {t0, t1} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have hTget : T[t] = S[i.1 + t.1]'(by omega) := by
          simp [T, List.getElem_take, List.getElem_drop]
        rw [hTget, isUnit_iff_odd_val hr]
        constructor
        · intro ht_odd
          by_cases h0 : t.1 = 0
          · exact Or.inl (Fin.ext h0)
          · by_cases h1 : t.1 = j'.1 - i.1
            · exact Or.inr (Fin.ext h1)
            · exfalso
              exact hmid_even ⟨i.1 + t.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) ht_odd
        · rintro (rfl | rfl)
          · simpa [t0] using hi
          · have hidx : i.1 + (j'.1 - i.1) = j'.1 := by omega
            simpa [t1, hidx] using hj'_odd
      have hU_ne : (Finset.univ.filter fun t : Fin T.length ↦ IsUnit T[t]).Nonempty := by
        rw [hU_eq]; exact ⟨t0, by simp⟩
      have hU_even : Even (Finset.univ.filter fun t : Fin T.length ↦ IsUnit T[t]).card := by
        rw [hU_eq, Finset.card_pair ht01]; exact ⟨1, rfl⟩
      exact hno ⟨T, hTne, hTinf,
        isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two hU_ne hU_even⟩
    have hmid_odd : Odd (S[m]'hm).val := by
      by_contra hnotodd
      have hblock : ∃ T : List (ZMod (2 ^ r)),
          T.length = 2 ^ (r - 1) ∧ T <:+: S ∧ ∀ x ∈ T, 2 ∣ x.val := by
        by_cases hleft : ∃ k : Fin S.length, k.1 < m ∧ Odd S[k].val
        · rcases hleft with ⟨k, hkm, hkodd⟩
          refine ⟨S.drop m, by simp only [List.length_drop]; omega,
            (List.drop_suffix m S).isInfix, fun x hx ↦ ?_⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
          have hget : (S.drop m)[t]'ht = S[m + t]'(by simp at ht; omega) := List.getElem_drop
          rw [hget, ← even_iff_two_dvd, ← Nat.not_odd_iff_even]
          intro hodd'
          have heq := hatmost1 k ⟨m + t, by simp at ht; omega⟩ hkodd hodd'
          have := congrArg Fin.val heq
          dsimp at this
          omega
        · have hleft' : ∀ k : Fin S.length, k.1 < m → ¬ Odd S[k].val :=
            fun k hk hodd ↦ hleft ⟨k, hk, hodd⟩
          refine ⟨S.take (2 ^ (r - 1)), List.length_take_of_le (by omega),
            (List.take_prefix _ S).isInfix, fun x hx ↦ ?_⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
          have htlt : t < 2 ^ (r - 1) := by simp [List.length_take] at ht; omega
          have hget : (S.take (2 ^ (r - 1)))[t]'ht = S[t]'(by omega) := List.getElem_take
          rw [hget, ← even_iff_two_dvd, ← Nat.not_odd_iff_even]
          by_cases htm : t = m
          · subst htm; exact hnotodd
          · exact hleft' ⟨t, by omega⟩ (by dsimp; omega)
      rcases hblock with ⟨T, hTlen, hTinf, hTeven⟩
      have hT'len :
          Module.weightedConsecZeroSum (ZMod (2 ^ (r - 1))) (ZMod (2 ^ (r - 1)))
            (ZMod.unitPowSet (2 ^ (r - 1)) 1) ≤ (T.map halve).length := by
        rw [weightedConsecZeroSum_unitPowSet_one_pow_two, List.length_map, hTlen]
      have hT'consec :
          (T.map halve).HasWeightedConsecZeroSum (ZMod.unitPowSet (2 ^ (r - 1)) 1) :=
        Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le
          (ZMod.unitPowSet_nonempty _ 1) hT'len
      exact hno ((hasWeightedConsecZeroSum_of_halve hr hTeven hT'consec).mono hTinf)
    have hall_even : ∀ i : Fin S.length, i.1 ≠ m → 2 ∣ S[i].val := by
      intro i hi
      rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]
      intro hodd
      have heq := hatmost1 i ⟨m, hm⟩ hodd hmid_odd
      exact hi (congrArg Fin.val heq)
    obtain ⟨hS₁_even, hS₂_even⟩ := halves_even hall_even
    refine ⟨hall_even, hmid_odd, ?_, ?_⟩
    · refine ⟨by rw [weightedConsecZeroSum_unitPowSet_one_pow_two, List.length_map, hS₁_len],
        fun h1 ↦ hno ((hasWeightedConsecZeroSum_of_halve hr hS₁_even h1).mono
          (List.take_prefix m S).isInfix)⟩
    · refine ⟨by rw [weightedConsecZeroSum_unitPowSet_one_pow_two, List.length_map, hS₂_len],
        fun h2 ↦ hno ((hasWeightedConsecZeroSum_of_halve hr hS₂_even h2).mono
          (List.drop_suffix (2 ^ (r - 1)) S).isInfix)⟩
  · rintro ⟨hall_even, hmid_odd, hC₁, hC₂⟩
    obtain ⟨hS₁_even, hS₂_even⟩ := halves_even hall_even
    refine ⟨by rw [weightedConsecZeroSum_unitPowSet_one_pow_two, hS], ?_⟩
    intro hconsec
    rw [← hS_split] at hconsec
    rcases hconsec.infix_split with h1 | h2 | ⟨U, V, hU, hV, hW⟩
    · exact hC₁.2 (hasWeightedConsecZeroSum_halve_of_even hr hS₁_even h1)
    · exact hC₂.2 (hasWeightedConsecZeroSum_halve_of_even hr hS₂_even h2)
    · let W := U ++ [S[m]'hm] ++ V
      let i0 : Fin W.length := ⟨U.length, by simp [W]⟩
      have hWi0 : W[i0] = S[m]'hm := by
        simp [W, i0, List.append_assoc]
      have hWeven : ∀ j : Fin W.length, j ≠ i0 → 2 ∣ W[j].val := by
        intro j hjne
        have hjval : j.1 ≠ U.length := fun h ↦ hjne (Fin.ext h)
        by_cases hlt : j.1 < U.length
        · have hget : W[j] = U[j.1]'hlt := by
            simp [W, List.append_assoc, List.getElem_append_left hlt]
          rw [hget]
          exact hS₁_even _ (hU.subset (List.getElem_mem hlt))
        · have hgt : U.length + 1 ≤ j.1 := by omega
          have hvlt : j.1 - (U.length + 1) < V.length := by
            have := j.2
            simp only [W, List.length_append, List.length_singleton] at this
            omega
          have hget : W[j] = V[j.1 - (U.length + 1)]'hvlt := by
            have hle : (U ++ [S[m]'hm]).length ≤ j.1 := by simp; omega
            change (U ++ [S[m]'hm] ++ V)[j.1]'j.2 = V[j.1 - (U.length + 1)]'hvlt
            rw [List.getElem_append_right hle]
            simp only [List.length_append, List.length_singleton]
          rw [hget]
          exact hS₂_even _ (hV.subset (List.getElem_mem hvlt))
      exact not_isWeightedZeroSum_of_unique_odd hr (hWi0 ▸ hmid_odd) hWeven hW

end CExtremalCharacterization

/-! ### 4. Classification of $C$-Extremal Sequences in $\mathbb Z_8$ -/

section ZMod8Example

/-- A sequence `S` in `ZMod 8` is `C`-extremal for `U(8)` if and only if there exist units
`a₁, ..., a₇ : (ZMod 8)ˣ` such that
`S = [4 * a₁, 2 * a₂, 4 * a₃, a₄, 4 * a₅, 2 * a₆, 4 * a₇]`. -/
theorem isCExtremal_eight_iff (S : List (ZMod 8)) :
    IsCExtremal 8 (ZMod.unitPowSet 8 1) S ↔
      ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : (ZMod 8)ˣ,
        S = [4 * (a₁ : ZMod 8), 2 * (a₂ : ZMod 8), 4 * (a₃ : ZMod 8), (a₄ : ZMod 8),
          4 * (a₅ : ZMod 8), 2 * (a₆ : ZMod 8), 4 * (a₇ : ZMod 8)] := by
  have hnil1 : IsCExtremal 1 (ZMod.unitPowSet 1 1) [] := by
    refine ⟨?_, List.not_hasWeightedConsecZeroSum_nil _⟩
    change ([] : List (ZMod (2 ^ 0))).length =
      Module.weightedConsecZeroSum (ZMod (2 ^ 0)) (ZMod (2 ^ 0)) (ZMod.unitPowSet (2 ^ 0) 1) - 1
    rw [weightedConsecZeroSum_unitPowSet_one_pow_two 0]
    rfl
  have h1 : ∀ z : ZMod 2,
      IsCExtremal 2 (ZMod.unitPowSet 2 1) [z] ↔ Odd z.val := by
    intro z
    refine (isCExtremal_pow_two_iff (r := 1) (S := [z]) (by omega) rfl).trans ?_
    constructor
    · exact fun h ↦ h.2.1
    · refine fun h ↦ ⟨fun ⟨i, hi⟩ hne ↦ ?_, h, hnil1, hnil1⟩
      simp at hi
      exact (hne (by dsimp; omega)).elim
  have h2 : ∀ y₁ y₂ y₃ : ZMod 4,
      IsCExtremal 4 (ZMod.unitPowSet 4 1) [y₁, y₂, y₃] ↔
        2 ∣ y₁.val ∧ Odd ((y₁.val / 2 : ℕ) : ZMod 2).val ∧
        Odd y₂.val ∧
        2 ∣ y₃.val ∧ Odd ((y₃.val / 2 : ℕ) : ZMod 2).val := by
    intro y₁ y₂ y₃
    refine (isCExtremal_pow_two_iff (r := 2) (S := [y₁, y₂, y₃]) (by omega) rfl).trans ?_
    constructor
    · rintro ⟨hall, hodd2, hy1, hy3⟩
      exact ⟨hall ⟨0, by simp⟩ (by dsimp; omega), (h1 _).mp hy1, hodd2,
        hall ⟨2, by simp⟩ (by dsimp; omega), (h1 _).mp hy3⟩
    · rintro ⟨hd1, hy1, hodd2, hd3, hy3⟩
      refine ⟨fun ⟨i, hi⟩ hne ↦ ?_, hodd2, (h1 _).mpr hy1, (h1 _).mpr hy3⟩
      rcases i with _ | _ | _ | i
      · exact hd1
      · exact (hne rfl).elim
      · exact hd3
      · simp at hi
        omega
  constructor
  · intro hC
    have hlen : S.length = 7 := by
      have h1' := hC.1
      have hc8 : Module.weightedConsecZeroSum (ZMod 8) (ZMod 8) (ZMod.unitPowSet 8 1) = 8 :=
        weightedConsecZeroSum_unitPowSet_one_pow_two 3
      omega
    rcases S with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp at hlen
    rcases (isCExtremal_pow_two_iff (r := 3)
      (S := [x₁, x₂, x₃, x₄, x₅, x₆, x₇]) (by omega) rfl).mp hC with
      ⟨hall, hodd4, hC1, hC2⟩
    rcases (h2 _ _ _).mp hC1 with ⟨h4_1, ho_1, ho_2, h4_3, ho_3⟩
    rcases (h2 _ _ _).mp hC2 with ⟨h4_5, ho_5, ho_6, h4_7, ho_7⟩
    obtain ⟨a₁, rfl⟩ := (zmod8_four_mul_unit_iff x₁).mp
      ⟨hall ⟨0, by simp⟩ (by dsimp; omega), h4_1, ho_1⟩
    obtain ⟨a₂, rfl⟩ := (zmod8_two_mul_unit_iff x₂).mp
      ⟨hall ⟨1, by simp⟩ (by dsimp; omega), ho_2⟩
    obtain ⟨a₃, rfl⟩ := (zmod8_four_mul_unit_iff x₃).mp
      ⟨hall ⟨2, by simp⟩ (by dsimp; omega), h4_3, ho_3⟩
    obtain ⟨a₄, rfl⟩ := (zmod8_odd_iff x₄).mp hodd4
    obtain ⟨a₅, rfl⟩ := (zmod8_four_mul_unit_iff x₅).mp
      ⟨hall ⟨4, by simp⟩ (by dsimp; omega), h4_5, ho_5⟩
    obtain ⟨a₆, rfl⟩ := (zmod8_two_mul_unit_iff x₆).mp
      ⟨hall ⟨5, by simp⟩ (by dsimp; omega), ho_6⟩
    obtain ⟨a₇, rfl⟩ := (zmod8_four_mul_unit_iff x₇).mp
      ⟨hall ⟨6, by simp⟩ (by dsimp; omega), h4_7, ho_7⟩
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, rfl⟩
  · rintro ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, rfl⟩
    refine (isCExtremal_pow_two_iff (r := 3)
      (S := [4 * (a₁ : ZMod 8), 2 * (a₂ : ZMod 8), 4 * (a₃ : ZMod 8), (a₄ : ZMod 8),
        4 * (a₅ : ZMod 8), 2 * (a₆ : ZMod 8), 4 * (a₇ : ZMod 8)]) (by omega) rfl).mpr ?_
    have hx1 := (zmod8_four_mul_unit_iff _).mpr ⟨a₁, rfl⟩
    have hx2 := (zmod8_two_mul_unit_iff _).mpr ⟨a₂, rfl⟩
    have hx3 := (zmod8_four_mul_unit_iff _).mpr ⟨a₃, rfl⟩
    have hx4 := (zmod8_odd_iff _).mpr ⟨a₄, rfl⟩
    have hx5 := (zmod8_four_mul_unit_iff _).mpr ⟨a₅, rfl⟩
    have hx6 := (zmod8_two_mul_unit_iff _).mpr ⟨a₆, rfl⟩
    have hx7 := (zmod8_four_mul_unit_iff _).mpr ⟨a₇, rfl⟩
    refine ⟨fun ⟨i, hi⟩ hne ↦ ?_, hx4,
      (h2 _ _ _).mpr ⟨hx1.2.1, hx1.2.2, hx2.2, hx3.2.1, hx3.2.2⟩,
      (h2 _ _ _).mpr ⟨hx5.2.1, hx5.2.2, hx6.2, hx7.2.1, hx7.2.2⟩⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · exact hx1.1
    · exact hx2.1
    · exact hx3.1
    · exact (hne rfl).elim
    · exact hx5.1
    · exact hx6.1
    · exact hx7.1
    · simp at hi
      omega

end ZMod8Example

end Papers.arxiv_2203_02665
