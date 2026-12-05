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

public import Papers.arxiv_2203_02665.UnitWeightedGao

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Characterization of $E$-Extremal Sequences for $U(2^r)$ (`arXiv:2203.02665`, Section 6)

This module formalizes the complete characterization of $E$-extremal sequences for $U(2^r)$ and
the explicit $\mathbb Z_8$ example from Section 6 of Santanu Mondal, Krishnendu Paul, and
Shameek Paul, *On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665`), under
standard Lean axioms.

## Main declarations

- **Canonical $E$-extremal model**:
  `eExtremalCanonical` (`eExtremalCanonical_def`, `eExtremalCanonical_length`).
- **Sufficiency and necessity in $\mathbb Z_{2^r}$ (Theorems 6.4 & 6.6)**:
  `isEExtremal_of_areEquiv_canonical`, `areEquiv_canonical_of_isEExtremal`,
  `isEExtremal_pow_two_iff`.
- **Explicit $\mathbb Z_8$ example**: `isEExtremal_eight_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 6 (lines 473–517):
- Theorem 6.4 (lines 473–483): `isEExtremal_of_areEquiv_canonical`.
- Theorem 6.6 (lines 492–512): `areEquiv_canonical_of_isEExtremal`, `isEExtremal_pow_two_iff`.
- $\mathbb Z_8$ example (lines 514–516): `isEExtremal_eight_iff`.
-/

public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

/-! ### 1. Canonical $E$-Extremal Sequences and Helpers -/

section EExtremalPowTwo

private lemma coe_top_eq_unitPowSet_one (n : ℕ) :
    Units.val '' ((⊤ : Subgroup (ZMod n)ˣ) : Set (ZMod n)ˣ) = ZMod.unitPowSet n 1 := by
  ext x
  simp only [Set.mem_image, Subgroup.coe_top, Set.mem_univ, true_and, ZMod.mem_unitPowSet_iff,
    pow_one]

private lemma exists_sublist_of_finset {α : Type*} (S : List α) (I : Finset (Fin S.length)) :
    ∃ T : List α, T.length = I.card ∧ T <+ S ∧
      ∃ e : Fin T.length ≃ I, ∀ k : Fin T.length, T[k] = S[(e k).1] := by
  classical
  let L : List (Fin S.length) := (List.finRange S.length).filter (fun i ↦ decide (i ∈ I))
  have hnd : L.Nodup := (List.nodup_finRange S.length).filter _
  have hto : L.toFinset = I := by ext i; simp [L]
  have hLlen : L.length = I.card := by rw [← List.toFinset_card_of_nodup hnd, hto]
  let T : List α := L.map fun i ↦ S[i]
  have hTlen : T.length = I.card := by rw [List.length_map, hLlen]
  have hTsub : T <+ S := by
    have h1 : L <+ List.finRange S.length := List.filter_sublist
    have h2 : (List.finRange S.length).map (fun i ↦ S[i]) = S :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    exact h2 ▸ h1.map _
  let f : Fin T.length → I := fun k ↦
    ⟨L[k.1]'(by simpa [T] using k.2), by
      have hm : L[k.1]'(by simpa [T] using k.2) ∈ L := List.getElem_mem _
      exact of_decide_eq_true (List.mem_filter.mp hm).2⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h1 : L[k₁.1]'(by simpa [T] using k₁.2) = L[k₂.1]'(by simpa [T] using k₂.2) :=
      congrArg Subtype.val h
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨k₁.1, by simpa [T] using k₁.2⟩) (a₂ := ⟨k₂.1, by simpa [T] using k₂.2⟩) h1
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hcard : Fintype.card (Fin T.length) = Fintype.card I := by
    rw [Fintype.card_fin, Fintype.card_coe, hTlen]
  let e : Fin T.length ≃ I :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  refine ⟨T, hTlen, hTsub, e, fun k ↦ ?_⟩
  simp [T, e, f]

private lemma isUnit_pow_two_iff {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    IsUnit x ↔ ¬ 2 ∣ x.val := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have h1 : IsUnit x ↔ Nat.Coprime x.val (2 ^ r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.isUnit_iff_coprime x.val (2 ^ r)
  rw [h1, Nat.coprime_pow_right_iff (by omega : 0 < r), Nat.coprime_comm,
    Nat.prime_two.coprime_iff_not_dvd]

/-- The canonical `E`-extremal sequence in `ZMod (2 ^ r)` parameterized by `m`:
one copy of each `2^i` for `i = 0, ..., r - 2`, followed by `m` copies of `2^(r - 1)` and
`2^r - m` copies of `0`. For `r ≥ 1` and odd `m ∈ [1, 2^r - 1]`, it has length `2^r + r - 1`. -/
def eExtremalCanonical (r m : ℕ) : List (ZMod (2 ^ r)) :=
  ((List.range (r - 1)).map fun i ↦ ((2 ^ i : ℕ) : ZMod (2 ^ r))) ++
    List.replicate m ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) ++
    List.replicate (2 ^ r - m) (0 : ZMod (2 ^ r))

theorem eExtremalCanonical_def (r m : ℕ) :
    eExtremalCanonical r m =
      ((List.range (r - 1)).map fun i ↦ ((2 ^ i : ℕ) : ZMod (2 ^ r))) ++
        List.replicate m ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) ++
        List.replicate (2 ^ r - m) (0 : ZMod (2 ^ r)) := by
  rw [eExtremalCanonical]

theorem eExtremalCanonical_length {r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ 2 ^ r) :
    (eExtremalCanonical r m).length = 2 ^ r + r - 1 := by
  simp only [eExtremalCanonical, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  omega

private lemma not_isWeightedZeroSum_of_unique_lowest_pow_two {r i0 : ℕ} (hi0 : i0 < r)
    {T : List (ZMod (2 ^ r))}
    (hex : ∃ j0 : Fin T.length,
      (2 ^ i0 ∣ T[j0].val ∧ ¬ 2 ^ (i0 + 1) ∣ T[j0].val) ∧
      ∀ j : Fin T.length, j ≠ j0 → 2 ^ (i0 + 1) ∣ T[j].val) :
    ¬ T.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  rcases hex with ⟨j0, ⟨_, hndiv0⟩, hrest⟩
  rintro ⟨a, ha, hsum⟩
  have hdvd_mod : 2 ^ (i0 + 1) ∣ 2 ^ r := pow_dvd_pow 2 hi0
  have hsum_val : 2 ^ (i0 + 1) ∣ (∑ j : Fin T.length, (a j).val * T[j].val) := by
    have hcast : (((∑ j : Fin T.length, (a j).val * T[j].val : ℕ) : ZMod (2 ^ r))) = 0 := by
      push_cast
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_eq_mul]
    exact dvd_trans hdvd_mod ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  have hrest_sum : 2 ^ (i0 + 1) ∣ ∑ j ∈ Finset.univ.erase j0, (a j).val * T[j].val := by
    refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (hrest j (Finset.ne_of_mem_erase hj)) _
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin T.length ↦ (a j).val * T[j].val)
    (Finset.mem_univ j0)
  rw [← hsplit] at hsum_val
  have hj0_dvd : 2 ^ (i0 + 1) ∣ (a j0).val * T[j0].val :=
    (Nat.dvd_add_left hrest_sum).mp hsum_val
  have ha0_unit : IsUnit (a j0) := by
    have hmem := ha j0
    rw [ZMod.unitPowSet_one_exponent] at hmem
    exact hmem
  have ha0_odd : ¬ 2 ∣ (a j0).val := (isUnit_pow_two_iff (by omega) (a j0)).mp ha0_unit
  have ha0_cop : Nat.Coprime (a j0).val (2 ^ (i0 + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ha0_odd).symm.pow_right (i0 + 1)
  exact hndiv0 (ha0_cop.symm.dvd_of_dvd_mul_left hj0_dvd)

private lemma not_isWeightedZeroSum_of_odd_top_layer {r : ℕ} (hr : 1 ≤ r)
    {T : List (ZMod (2 ^ r))}
    (hall : ∀ x ∈ T, x = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) ∨ x = 0)
    (hodd : Odd (Finset.univ.filter fun j : Fin T.length ↦
      T[j] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))).card) :
    ¬ T.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
  classical
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have htop_lt : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
  have htop_val : (((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))).val = 2 ^ (r - 1) :=
    ZMod.val_natCast_of_lt htop_lt
  have hpow2 : 2 ^ (r - 1) * 2 = 2 ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  have hmul_odd : ∀ q : ℕ,
      ((2 * q + 1 : ℕ) : ZMod (2 ^ r)) * ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) =
        ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
    intro q
    calc
      ((2 * q + 1 : ℕ) : ZMod (2 ^ r)) * ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))
          = ((q * 2 ^ r + 2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
            rw [← Nat.cast_mul]; congr 1; rw [← hpow2]; ring
      _ = ((q : ZMod (2 ^ r)) * ((2 ^ r : ℕ) : ZMod (2 ^ r))) +
            ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
            rw [Nat.cast_add, Nat.cast_mul]
      _ = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
            rw [ZMod.natCast_self, mul_zero, zero_add]
  rintro ⟨a, ha, hsum⟩
  have hterm : ∀ j : Fin T.length,
      a j • T[j] = if T[j] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))
        then ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) else 0 := by
    intro j
    rcases hall T[j] (List.getElem_mem j.2) with hj | hj
    · simp only [hj, ↓reduceIte, smul_eq_mul]
      have ha_unit : IsUnit (a j) := by
        have hmem := ha j
        rw [ZMod.unitPowSet_one_exponent] at hmem
        exact hmem
      have ha_odd : Odd (a j).val := Nat.not_even_iff_odd.mp
        (fun hev ↦ (isUnit_pow_two_iff hr (a j)).mp ha_unit (even_iff_two_dvd.mp hev))
      rcases ha_odd with ⟨q, hq⟩
      rw [← ZMod.natCast_zmod_val (a j), hq]
      exact hmul_odd q
    · have hne_top : (0 : ZMod (2 ^ r)) ≠ ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_zero, htop_val] at this
        have := Nat.two_pow_pos (r - 1); omega
      simp only [hj, hne_top, ↓reduceIte, smul_zero]
  simp_rw [hterm] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  rcases hodd with ⟨q, hq⟩
  rw [hq, hmul_odd q] at hsum
  have := congrArg ZMod.val hsum
  rw [htop_val, ZMod.val_zero] at this
  have := Nat.two_pow_pos (r - 1); omega

/-! ### 2. Sufficiency: Canonical Equivalence Implies $E$-Extremality -/

/-- Any sequence in `ZMod (2 ^ r)` (`r ≥ 1`) which is `U(2 ^ r)`-equivalent to
`eExtremalCanonical r m` for some odd `m < 2 ^ r` is an `E`-extremal sequence for
`U(2 ^ r)`. -/
theorem isEExtremal_of_areEquiv_canonical {r m : ℕ} (hr : 1 ≤ r) (hm_odd : Odd m)
    (hm_lt : m < 2 ^ r) {S : List (ZMod (2 ^ r))}
    (heq : AreEquiv (2 ^ r) ⊤ S (eExtremalCanonical r m)) :
    IsEExtremal (2 ^ r) (ZMod.unitPowSet (2 ^ r) 1) S := by
  classical
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  rw [← coe_top_eq_unitPowSet_one, heq.isEExtremal_iff, coe_top_eq_unitPowSet_one, isEExtremal_iff,
    weightedGao_unitPowSet_one_pow_two, eExtremalCanonical_length hr hm_lt.le]
  refine ⟨rfl, ?_⟩
  rintro ⟨T, hTlen, hTsub, hTwzs⟩
  let P1 : List (ZMod (2 ^ r)) := (List.range (r - 1)).map fun i ↦ ((2 ^ i : ℕ) : ZMod (2 ^ r))
  let P2 : List (ZMod (2 ^ r)) := List.replicate m ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))
  let P3 : List (ZMod (2 ^ r)) := List.replicate (2 ^ r - m) (0 : ZMod (2 ^ r))
  change T <+ (P1 ++ P2) ++ P3 at hTsub
  obtain ⟨T12, T3, hT_eq1, hT12_sub, hT3_sub⟩ := List.sublist_append_iff.mp hTsub
  obtain ⟨T1, T2, hT12_eq, hT1_sub, hT2_sub⟩ := List.sublist_append_iff.mp hT12_sub
  have hT_decomp : T = T1 ++ T2 ++ T3 := by rw [hT_eq1, hT12_eq]
  have hP1_nodup : P1.Nodup := by
    refine (List.nodup_range (n := r - 1)).map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hlt_i : 2 ^ i < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt_j : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hlt_i, ZMod.val_natCast_of_lt hlt_j] at hval
    exact Nat.pow_right_injective (by omega : 1 < 2) hval
  by_cases hT1ne : T1 ≠ []
  · let J : Finset ℕ := (Finset.range (r - 1)).filter fun i ↦
      ((2 ^ i : ℕ) : ZMod (2 ^ r)) ∈ T1
    have hJne : J.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil T1 hT1ne
      have hxP1 : x ∈ P1 := hT1_sub.subset hx
      rw [List.mem_map] at hxP1
      rcases hxP1 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩⟩
    let i0 : ℕ := J.min' hJne
    have hi0_mem : i0 ∈ J := Finset.min'_mem J hJne
    have hi0_lt_sub : i0 < r - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1
    have hi0_in_T1 : ((2 ^ i0 : ℕ) : ZMod (2 ^ r)) ∈ T1 := (Finset.mem_filter.mp hi0_mem).2
    have hT1_nodup : T1.Nodup := hP1_nodup.sublist hT1_sub
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp hi0_in_T1
    let j0 : Fin T.length := ⟨k0, by rw [hT_decomp, List.length_append, List.length_append]; omega⟩
    have hTj0 : T[j0] = ((2 ^ i0 : ℕ) : ZMod (2 ^ r)) := by
      have h1 : T[k0]'(by rw [hT_decomp, List.length_append, List.length_append]; omega) =
          (T1 ++ T2 ++ T3)[k0]'(by rw [List.length_append, List.length_append]; omega) := by
        simp [hT_decomp]
      rw [Fin.getElem_fin, h1, List.getElem_append_left (by simp; omega),
        List.getElem_append_left hk0_lt, hk0_eq]
    have hval_i0 : T[j0].val = 2 ^ i0 := by
      rw [hTj0, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
    have hnot_wzs : ¬ T.IsWeightedZeroSum (ZMod.unitPowSet (2 ^ r) 1) := by
      refine not_isWeightedZeroSum_of_unique_lowest_pow_two (i0 := i0) (by omega)
        ⟨j0, ⟨by rw [hval_i0], by
          rw [hval_i0]
          intro h
          have := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h
          omega⟩, fun j hjne ↦ ?_⟩
      have hj_in_decomp : j.1 < T1.length ∨ (T1.length ≤ j.1 ∧ j.1 < T1.length + T2.length) ∨
          T1.length + T2.length ≤ j.1 := by omega
      rcases hj_in_decomp with h1 | ⟨h1, h2⟩ | h2
      · have hTj_eq : T[j] = T1[j.1]'h1 := by
          have h : T[j.1] = (T1 ++ T2 ++ T3)[j.1]'(by rw [← hT_decomp]; exact j.2) := by
            simp [hT_decomp]
          rw [Fin.getElem_fin, h, List.getElem_append_left (by simp; omega),
            List.getElem_append_left h1]
        have hxP1 : T1[j.1]'h1 ∈ P1 := hT1_sub.subset (List.getElem_mem h1)
        rw [List.mem_map] at hxP1
        rcases hxP1 with ⟨i, hi, hi_eq⟩
        rw [List.mem_range] at hi
        have hiJ : i ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hi, hi_eq ▸ List.getElem_mem h1⟩
        have hi_ge : i0 ≤ i := Finset.min'_le J i hiJ
        have hi_ne : i ≠ i0 := by
          rintro rfl
          have hget_eq : T1[j.1]'h1 = T1[k0]'hk0_lt := by rw [← hi_eq, hk0_eq]
          have hidx_eq := (List.nodup_iff_injective_getElem.mp hT1_nodup)
            (a₁ := ⟨j.1, h1⟩) (a₂ := ⟨k0, hk0_lt⟩) hget_eq
          exact hjne (Fin.ext (by simpa [j0] using congrArg Fin.val hidx_eq))
        rw [hTj_eq, ← hi_eq, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
        exact pow_dvd_pow 2 (by omega)
      · have hTj_eq : T[j] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
          have h : T[j.1] = (T1 ++ T2 ++ T3)[j.1]'(by rw [← hT_decomp]; exact j.2) := by
            simp [hT_decomp]
          have hlt2 : j.1 - T1.length < T2.length := by omega
          have hmem : T2[j.1 - T1.length]'hlt2 ∈ P2 := hT2_sub.subset (List.getElem_mem hlt2)
          rw [Fin.getElem_fin, h, List.getElem_append_left (by simp; omega),
            List.getElem_append_right h1]
          exact List.eq_of_mem_replicate hmem
        rw [hTj_eq, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
        exact pow_dvd_pow 2 (by omega)
      · have hTj_eq : T[j] = 0 := by
          have h : T[j.1] = (T1 ++ T2 ++ T3)[j.1]'(by rw [← hT_decomp]; exact j.2) := by
            simp [hT_decomp]
          have hlt3 : j.1 - (T1.length + T2.length) < T3.length := by
            have hTlen' : T.length = T1.length + T2.length + T3.length := by
              rw [hT_decomp, List.length_append, List.length_append]
            omega
          have hmem : T3[j.1 - (T1.length + T2.length)]'hlt3 ∈ P3 :=
            hT3_sub.subset (List.getElem_mem hlt3)
          rw [Fin.getElem_fin, h, List.getElem_append_right (by simp; omega)]
          simpa [List.length_append] using List.eq_of_mem_replicate hmem
        rw [hTj_eq, ZMod.val_zero]
        exact dvd_zero _
    exact hnot_wzs hTwzs
  · push Not at hT1ne
    subst hT1ne
    simp only [List.nil_append] at hT_decomp
    have hT2_le : T2.length ≤ m := by simpa [P2] using hT2_sub.length_le
    have hT3_le : T3.length ≤ 2 ^ r - m := by simpa [P3] using hT3_sub.length_le
    have hTlen_sum : T2.length + T3.length = 2 ^ r := by
      rw [← List.length_append, ← hT_decomp, hTlen]
    have hT2_eq_len : T2.length = m := by omega
    have hT3_eq_len : T3.length = 2 ^ r - m := by omega
    have hT2_eq : T2 = P2 := hT2_sub.eq_of_length (by simp [P2, hT2_eq_len])
    have hT3_eq : T3 = P3 := hT3_sub.eq_of_length (by simp [P3, hT3_eq_len])
    have hall : ∀ x ∈ T, x = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) ∨ x = 0 := by
      intro x hx
      rw [hT_decomp, hT2_eq, hT3_eq, List.mem_append] at hx
      rcases hx with hx2 | hx3
      · exact Or.inl (List.eq_of_mem_replicate hx2)
      · exact Or.inr (List.eq_of_mem_replicate hx3)
    have htop_ne_zero : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      have hlt_pow : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [ZMod.val_natCast_of_lt hlt_pow, ZMod.val_zero] at hval
      have := Nat.two_pow_pos (r - 1); omega
    have hcard_top : (Finset.univ.filter fun j : Fin T.length ↦
        T[j] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))).card = m := by
      have hset : (Finset.univ.filter fun j : Fin T.length ↦
          T[j] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))) =
          Finset.univ.filter fun j : Fin T.length ↦ j.1 < m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h : T[j.1] = (P2 ++ P3)[j.1]'(by rw [← hT2_eq, ← hT3_eq, ← hT_decomp]; exact j.2) := by
          simp [hT_decomp, hT2_eq, hT3_eq]
        rw [Fin.getElem_fin, h]
        by_cases hlt : j.1 < m
        · have hlt' : j.1 < P2.length := by simpa [P2] using hlt
          rw [List.getElem_append_left hlt']
          simp [P2, hlt]
        · have hge' : P2.length ≤ j.1 := by simp [P2]; omega
          have hP2len : P2.length = m := List.length_replicate
          have hP3len : P3.length = 2 ^ r - m := List.length_replicate
          have hj_lt : j.1 < 2 ^ r := by omega
          rw [List.getElem_append_right hge']
          have h0 : P3[j.1 - P2.length]'(by omega) = 0 :=
            List.eq_of_mem_replicate (List.getElem_mem _)
          rw [h0]
          exact ⟨fun h0' ↦ (htop_ne_zero h0'.symm).elim, fun hlt' ↦ (hlt hlt').elim⟩
      rw [hset]
      refine (Finset.card_nbij' (fun j : Fin T.length ↦ j.1)
        (fun k : ℕ ↦ if hk : k < T.length then ⟨k, hk⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_).trans
        (by rw [Finset.card_range])
      · intro j hj; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        have hkt : k < T.length := by omega
        simp [hkt, hk]
      · intro j _
        simp only [j.2, ↓reduceDIte]
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        have hkt : k < T.length := by omega
        simp [hkt]
    exact not_isWeightedZeroSum_of_odd_top_layer hr hall (hcard_top ▸ hm_odd) hTwzs

/-! ### 3. Necessity: $E$-Extremality Implies Canonical Equivalence -/

private lemma exists_even_layer_sublist {r s : ℕ} (hs : s < r) {S : List (ZMod (2 ^ r))}
    {U : Finset (Fin S.length)}
    (hdiv : ∀ j ∈ U, 2 ^ s ∣ S[j].val)
    (hge2 : 2 ≤ (U.filter fun j ↦ ¬ 2 ^ (s + 1) ∣ S[j].val).card)
    {t : ℕ} (ht_even : Even t) (ht_pos : 0 < t) (ht_le : t ≤ U.card - 1) :
    HasWeightedZeroSumSubseqOfLength (ZMod.unitPowSet (2 ^ r) 1) t S := by
  classical
  set A : Finset (Fin S.length) := U.filter fun j ↦ ¬ 2 ^ (s + 1) ∣ S[j].val
  set B : Finset (Fin S.length) := U \ A
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_card : A.card + B.card = U.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  let aMax : ℕ := if Even A.card then A.card else A.card - 1
  have haMax_even : Even aMax := by
    dsimp only [aMax]
    rcases Nat.even_or_odd A.card with h | ⟨k, hk⟩
    · simp [h]
    · have hnot : ¬ Even A.card := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
      simp only [hnot, ↓reduceIte]
      exact ⟨k, by omega⟩
  have haMax_ge2 : 2 ≤ aMax := by
    dsimp only [aMax]
    rcases Nat.even_or_odd A.card with h | ⟨k, hk⟩
    · simp [h]; omega
    · have hnot : ¬ Even A.card := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
      simp only [hnot, ↓reduceIte]; omega
  have haMax_le : aMax ≤ A.card := by dsimp only [aMax]; split_ifs <;> omega
  have hA_sub_aMax : A.card ≤ aMax + 1 := by dsimp only [aMax]; split_ifs <;> omega
  let a : ℕ := min aMax t
  have ha_even : Even a := by
    dsimp only [a]
    rcases le_total aMax t with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have ha_ge2 : 2 ≤ a := by
    rcases ht_even with ⟨k, hk⟩
    have : 2 ≤ t := by omega
    exact le_min haMax_ge2 this
  have ha_leA : a ≤ A.card := (min_le_left _ _).trans haMax_le
  have ha_let : a ≤ t := min_le_right _ _
  have htb_leB : t - a ≤ B.card := by
    dsimp only [a]
    rcases le_total aMax t with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq ha_leA
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq htb_leB
  let I : Finset (Fin S.length) := A' ∪ B'
  have hdisj' : Disjoint A' B' := hAB_disj.mono hA'sub hB'sub
  have hIcard : I.card = t := by
    rw [Finset.card_union_of_disjoint hdisj', hA'card, hB'card]; omega
  have hIU : I ⊆ U := Finset.union_subset (hA'sub.trans (Finset.filter_subset _ _))
    (hB'sub.trans Finset.sdiff_subset)
  obtain ⟨T, hTlen, hTsub, e, he⟩ := exists_sublist_of_finset S I
  have hcard_layer :
      (Finset.univ.filter fun k : Fin T.length ↦
        2 ^ s ∣ T[k].val ∧ ¬ 2 ^ (s + 1) ∣ T[k].val).card = A'.card := by
    refine Finset.card_nbij' (fun k ↦ (e k).1)
      (fun j ↦ if hj : j ∈ I then e.symm ⟨j, hj⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [he k] at hk
      rcases Finset.mem_union.mp (e k).2 with hA' | hB'
      · exact hA'
      · exfalso
        have hnotA : (e k).1 ∉ A := (Finset.mem_sdiff.mp (hB'sub hB')).2
        exact hnotA (Finset.mem_filter.mpr ⟨hIU (e k).2, hk.2⟩)
    · intro j hj
      have hjI : j ∈ I := Finset.mem_union_left B' hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hjI, ↓reduceDIte]
      have hget : T[e.symm ⟨j, hjI⟩] = S[j] := by
        rw [he]; exact congrArg (fun x : I ↦ S[x.1]) (e.apply_symm_apply ⟨j, hjI⟩)
      rw [hget]
      exact ⟨hdiv j (hIU hjI), (Finset.mem_filter.mp (hA'sub hj)).2⟩
    · intro k _
      simp only [(e k).2, ↓reduceDIte]
      exact e.symm_apply_apply k
    · intro j hj
      have hjI : j ∈ I := Finset.mem_union_left B' hj
      simp only [hjI, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjI⟩)
  refine ⟨T, hTlen.trans hIcard, hTsub, ?_⟩
  refine isWeightedZeroSum_unitPowSet_one_of_even_layer_pow_two hs ?_
    (Finset.card_pos.mp (by rw [hcard_layer, hA'card]; omega))
    (by rw [hcard_layer, hA'card]; exact ha_even)
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hek : T[k] = S[(e ⟨k, hk⟩).1] := he ⟨k, hk⟩
  rw [hek]
  exact hdiv _ (hIU (e ⟨k, hk⟩).2)

private lemma exists_unit_mul_pow_two_of_layer {r s : ℕ} (x : ZMod (2 ^ r))
    (hdvd : 2 ^ s ∣ x.val) (hnot : ¬ 2 ^ (s + 1) ∣ x.val) :
    ∃ u : (ZMod (2 ^ r))ˣ, x = (u : ZMod (2 ^ r)) * ((2 ^ s : ℕ) : ZMod (2 ^ r)) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  let q : ℕ := x.val / 2 ^ s
  have hxq : 2 ^ s * q = x.val := Nat.mul_div_cancel' hdvd
  have hq_odd : ¬ 2 ∣ q := by
    intro h2
    apply hnot
    rw [← hxq, pow_succ]
    exact mul_dvd_mul_left (2 ^ s) h2
  have hunit : IsUnit (q : ZMod (2 ^ r)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hq_odd).symm.pow_right r
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← hxq]
  push_cast
  ring

private lemma zmod_pow_two_eq_zero_of_dvd {r : ℕ} {x : ZMod (2 ^ r)} (h : 2 ^ r ∣ x.val) :
    x = 0 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact h

/-- If a sequence `S` in `ZMod (2 ^ r)` (`r ≥ 1`) is `E`-extremal for `U(2 ^ r)`, then there
exists an odd `m < 2 ^ r` such that `S` is `U(2 ^ r)`-equivalent to `eExtremalCanonical r m`. -/
theorem areEquiv_canonical_of_isEExtremal {r : ℕ} (hr : 1 ≤ r) {S : List (ZMod (2 ^ r))}
    (hE : IsEExtremal (2 ^ r) (ZMod.unitPowSet (2 ^ r) 1) S) :
    ∃ m : ℕ, Odd m ∧ m < 2 ^ r ∧ AreEquiv (2 ^ r) ⊤ S (eExtremalCanonical r m) := by
  classical
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have hSlen : S.length = 2 ^ r + r - 1 := by
    rw [hE.1, weightedGao_unitPowSet_one_pow_two]
  have hno : ¬ HasWeightedZeroSumSubseqOfLength (ZMod.unitPowSet (2 ^ r) 1) (2 ^ r) S := hE.2
  have h2r_even : Even (2 ^ r) := by
    refine ⟨2 ^ (r - 1), ?_⟩
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    omega
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  let L : ℕ → Finset (Fin S.length) := fun i ↦
    Finset.univ.filter fun j : Fin S.length ↦ 2 ^ i ∣ S[j].val ∧ ¬ 2 ^ (i + 1) ∣ S[j].val
  have hL_disj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) L := by
    intro a _ b _ hne
    change Disjoint (L a) (L b)
    rw [Finset.disjoint_left]
    intro j hja hjb
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hja.2 (dvd_trans (pow_dvd_pow 2 hlt) hjb.1)
    · exact hne rfl
    · exact hjb.2 (dvd_trans (pow_dvd_pow 2 hgt) hja.1)
  have hmem_layer_of_not_dvd : ∀ {s : ℕ} {j : Fin S.length}, ¬ 2 ^ s ∣ S[j].val →
      ∃ i < s, j ∈ L i := by
    intro s
    induction s with
    | zero => intro j hj; exact (hj (one_dvd _)).elim
    | succ s ih =>
      intro j hj
      by_cases hs : 2 ^ s ∣ S[j].val
      · exact ⟨s, Nat.lt_succ_self s, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs, hj⟩⟩
      · obtain ⟨i, hi, hji⟩ := ih hs
        exact ⟨i, Nat.lt_succ_of_lt hi, hji⟩
  have hcompl_div : ∀ s : ℕ,
      (Finset.univ \ (Finset.range s).biUnion L) =
        Finset.univ.filter fun j : Fin S.length ↦ 2 ^ s ∣ S[j].val := by
    intro s
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter]
    constructor
    · intro hnot
      by_contra hndvd
      obtain ⟨i, hi, hji⟩ := hmem_layer_of_not_dvd hndvd
      exact hnot ⟨i, hi, hji⟩
    · rintro hdvd ⟨i, hi, hji⟩
      exact (Finset.mem_filter.mp hji).2.2 (dvd_trans (pow_dvd_pow 2 hi) hdvd)
  have hL_le_one : ∀ s < r - 1, (L s).card ≤ 1 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hs
      let prev : Finset (Fin S.length) := (Finset.range s).biUnion L
      let U : Finset (Fin S.length) := Finset.univ \ prev
      have hprev_card : prev.card ≤ s := by
        calc
          prev.card ≤ ∑ i ∈ Finset.range s, (L i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.range s, 1 := Finset.sum_le_sum fun i hi ↦
              ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)
          _ = s := by simp
      have hU_card : 2 ^ r + 1 ≤ U.card := by
        have h1 : U.card + prev.card = S.length := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ prev),
            Finset.card_univ, Fintype.card_fin]
        omega
      have hU_eq : U = Finset.univ.filter fun j : Fin S.length ↦ 2 ^ s ∣ S[j].val :=
        hcompl_div s
      have hU_div : ∀ j ∈ U, 2 ^ s ∣ S[j].val := fun j hj ↦ by
        rw [hU_eq] at hj; exact (Finset.mem_filter.mp hj).2
      have hU_filter : (U.filter fun j ↦ ¬ 2 ^ (s + 1) ∣ S[j].val) = L s := by
        rw [hU_eq]
        ext j
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hgt
      have hge2 : 2 ≤ (U.filter fun j ↦ ¬ 2 ^ (s + 1) ∣ S[j].val).card := by
        rw [hU_filter]; omega
      exact hno (exists_even_layer_sublist (by omega : s < r) hU_div hge2 h2r_even h2r_pos
        (by omega))
  let low : Finset (Fin S.length) := (Finset.range (r - 1)).biUnion L
  let topU : Finset (Fin S.length) := Finset.univ \ low
  have hlow_card_eq : low.card = ∑ i ∈ Finset.range (r - 1), (L i).card :=
    Finset.card_biUnion (hL_disj.subset (Finset.range_mono (by omega)))
  have htopU_eq : topU = Finset.univ.filter fun j : Fin S.length ↦ 2 ^ (r - 1) ∣ S[j].val :=
    hcompl_div (r - 1)
  have htopU_div : ∀ j ∈ topU, 2 ^ (r - 1) ∣ S[j].val := fun j hj ↦ by
    rw [htopU_eq] at hj; exact (Finset.mem_filter.mp hj).2
  have htopU_filter : (topU.filter fun j ↦ ¬ 2 ^ ((r - 1) + 1) ∣ S[j].val) = L (r - 1) := by
    rw [htopU_eq]
    ext j
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlow_card_ge : r - 1 ≤ low.card := by
    by_contra hlt
    have htopU_card : 2 ^ r + 1 ≤ topU.card := by
      have h1 : topU.card + low.card = S.length := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ low),
          Finset.card_univ, Fintype.card_fin]
      omega
    by_cases hge2 : 2 ≤ (L (r - 1)).card
    · exact hno (exists_even_layer_sublist (by omega : r - 1 < r) htopU_div
        (by rwa [htopU_filter]) h2r_even h2r_pos (by omega))
    · let Z : Finset (Fin S.length) := topU \ L (r - 1)
      have hZcard : 2 ^ r ≤ Z.card := by
        have hsub : L (r - 1) ⊆ topU := by
          rw [← htopU_filter]; exact Finset.filter_subset _ _
        have h1 : Z.card + (L (r - 1)).card = topU.card :=
          Finset.card_sdiff_add_card_eq_card hsub
        omega
      obtain ⟨Z', hZ'sub, hZ'card⟩ := Finset.exists_subset_card_eq hZcard
      obtain ⟨T, hTlen, hTsub, e, he⟩ := exists_sublist_of_finset S Z'
      refine hno ⟨T, hTlen.trans hZ'card, hTsub, fun _ ↦ 1, fun _ ↦ ZMod.one_mem_unitPowSet _ 1, ?_⟩
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [he k]
      have hjZ : (e k).1 ∈ Z := hZ'sub (e k).2
      have hjtop : (e k).1 ∈ topU := (Finset.mem_sdiff.mp hjZ).1
      have hjnotL : (e k).1 ∉ L (r - 1) := (Finset.mem_sdiff.mp hjZ).2
      have hdiv_r : 2 ^ r ∣ S[(e k).1].val := by
        by_contra hnd
        exact hjnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htopU_div _ hjtop,
          by rwa [Nat.sub_add_cancel hr]⟩)
      simp [zmod_pow_two_eq_zero_of_dvd hdiv_r]
  have hL_eq_one : ∀ i < r - 1, (L i).card = 1 := by
    intro i hi
    by_contra hne1
    have h0 : (L i).card = 0 := by have := hL_le_one i hi; omega
    have hsum_lt : ∑ k ∈ Finset.range (r - 1), (L k).card < r - 1 := by
      have hlt_one : ∑ k ∈ Finset.range (r - 1), (L k).card < ∑ _k ∈ Finset.range (r - 1), 1 :=
        Finset.sum_lt_sum (fun k hk ↦ hL_le_one k (Finset.mem_range.mp hk))
          ⟨i, Finset.mem_range.mpr hi, by omega⟩
      simpa using hlt_one
    omega
  have hlow_eq : low.card = r - 1 := by
    rw [hlow_card_eq]
    calc
      ∑ i ∈ Finset.range (r - 1), (L i).card = ∑ _i ∈ Finset.range (r - 1), 1 :=
        Finset.sum_congr rfl fun i hi ↦ hL_eq_one i (Finset.mem_range.mp hi)
      _ = r - 1 := by simp
  have htopU_card : topU.card = 2 ^ r := by
    have h1 : topU.card + low.card = S.length := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ low),
        Finset.card_univ, Fintype.card_fin]
    omega
  set m : ℕ := (L (r - 1)).card
  have hLr_sub : L (r - 1) ⊆ topU := by rw [← htopU_filter]; exact Finset.filter_subset _ _
  have hm_le : m ≤ 2 ^ r := by rw [← htopU_card]; exact Finset.card_le_card hLr_sub
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hm_even
    obtain ⟨T, hTlen, hTsub, e, he⟩ := exists_sublist_of_finset S topU
    refine hno ⟨T, hTlen.trans htopU_card, hTsub, ?_⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · refine ⟨fun _ ↦ 1, fun _ ↦ ZMod.one_mem_unitPowSet _ 1, Finset.sum_eq_zero fun k _ ↦ ?_⟩
      rw [he k]
      have hjnot : (e k).1 ∉ L (r - 1) := by
        intro hmem
        have := Finset.card_pos.mpr ⟨(e k).1, hmem⟩
        omega
      have hdiv_r : 2 ^ r ∣ S[(e k).1].val := by
        by_contra hnd
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htopU_div _ (e k).2,
          by rwa [Nat.sub_add_cancel hr]⟩)
      simp [zmod_pow_two_eq_zero_of_dvd hdiv_r]
    · have hcard : (Finset.univ.filter fun k : Fin T.length ↦
          2 ^ (r - 1) ∣ T[k].val ∧ ¬ 2 ^ ((r - 1) + 1) ∣ T[k].val).card = m := by
        refine Finset.card_nbij' (fun k ↦ (e k).1)
          (fun j ↦ if hj : j ∈ topU then e.symm ⟨j, hj⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [he k] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        · intro j hj
          have hjt : j ∈ topU := hLr_sub hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hjt,
            ↓reduceDIte]
          have hget : T[e.symm ⟨j, hjt⟩] = S[j] := by
            rw [he]; exact congrArg (fun x : topU ↦ S[x.1]) (e.apply_symm_apply ⟨j, hjt⟩)
          rw [hget]; exact (Finset.mem_filter.mp hj).2
        · intro k _
          simp only [(e k).2, ↓reduceDIte]
          exact e.symm_apply_apply k
        · intro j hj
          have hjt : j ∈ topU := hLr_sub hj
          simp only [hjt, ↓reduceDIte]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjt⟩)
      refine isWeightedZeroSum_unitPowSet_one_of_even_layer_pow_two (by omega : r - 1 < r)
        (fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have hek : T[k] = S[(e ⟨k, hk⟩).1] := he ⟨k, hk⟩
          rw [hek]; exact htopU_div _ (e ⟨k, hk⟩).2)
        (Finset.card_pos.mp (hcard.symm ▸ hmpos)) (hcard.symm ▸ hm_even)
  have hm_lt : m < 2 ^ r := by
    by_contra hge
    have heq : m = 2 ^ r := by omega
    rw [heq] at hm_odd
    exact (Nat.not_even_iff_odd.mpr hm_odd) h2r_even
  refine ⟨m, hm_odd, hm_lt, ?_⟩
  let C := eExtremalCanonical r m
  have hClen : C.length = 2 ^ r + r - 1 := eExtremalCanonical_length hr hm_lt.le
  have hlen_eq : S.length = C.length := hSlen.trans hClen.symm
  let Z : Finset (Fin S.length) := topU \ L (r - 1)
  have hZ_card : Z.card = 2 ^ r - m := by
    have h1 : Z.card + m = topU.card := Finset.card_sdiff_add_card_eq_card hLr_sub
    omega
  let eLr : L (r - 1) ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let eZ : Z ≃ Fin (2 ^ r - m) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ_card])
  have hlow_unique : ∀ j ∈ low, ∃! i, i < r - 1 ∧ j ∈ L i := by
    intro j hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hj
    have hi_lt : i < r - 1 := Finset.mem_range.mp hi
    refine ⟨i, ⟨hi_lt, hji⟩, ?_⟩
    rintro i' ⟨hi', hji'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hL_disj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hne) hji' hji
  have hZ_mem : ∀ {j : Fin S.length}, j ∉ low → j ∉ L (r - 1) → j ∈ Z := fun {j} hj hjr ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, hjr⟩
  let φ : Fin S.length → Fin S.length := fun j ↦
    if hj : j ∈ low then
      ⟨(hlow_unique j hj).choose, by have := (hlow_unique j hj).choose_spec.1.1; omega⟩
    else if hjr : j ∈ L (r - 1) then
      ⟨(r - 1) + (eLr ⟨j, hjr⟩).1, by have := (eLr ⟨j, hjr⟩).2; omega⟩
    else
      ⟨(r - 1) + m + (eZ ⟨j, hZ_mem hj hjr⟩).1, by have := (eZ ⟨j, hZ_mem hj hjr⟩).2; omega⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h12
    have hval := congrArg Fin.val h12
    dsimp only [φ] at hval
    by_cases h1 : j₁ ∈ low
    · simp only [h1, ↓reduceDIte] at hval
      by_cases h2 : j₂ ∈ low
      · simp only [h2, ↓reduceDIte] at hval
        have hi1 := (hlow_unique j₁ h1).choose_spec.1
        have hi2 := (hlow_unique j₂ h2).choose_spec.1
        have hj2' : j₂ ∈ L (hlow_unique j₁ h1).choose := hval ▸ hi2.2
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hL_eq_one _ hi1.1)
        have h1u : j₁ = u := Finset.mem_singleton.mp (hu ▸ hi1.2)
        have h2u : j₂ = u := Finset.mem_singleton.mp (hu ▸ hj2')
        exact h1u.trans h2u.symm
      · simp only [h2, ↓reduceDIte] at hval
        have hlt1 := (hlow_unique j₁ h1).choose_spec.1.1
        by_cases h2r : j₂ ∈ L (r - 1)
        · simp only [h2r, ↓reduceDIte] at hval; omega
        · simp only [h2r, ↓reduceDIte] at hval; omega
    · simp only [h1, ↓reduceDIte] at hval
      by_cases h1r : j₁ ∈ L (r - 1)
      · simp only [h1r, ↓reduceDIte] at hval
        by_cases h2 : j₂ ∈ low
        · simp only [h2, ↓reduceDIte] at hval
          have := (hlow_unique j₂ h2).choose_spec.1.1; omega
        · simp only [h2, ↓reduceDIte] at hval
          by_cases h2r : j₂ ∈ L (r - 1)
          · simp only [h2r, ↓reduceDIte] at hval
            have hfeq : eLr ⟨j₁, h1r⟩ = eLr ⟨j₂, h2r⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (eLr.injective hfeq)
          · simp only [h2r, ↓reduceDIte] at hval
            have := (eLr ⟨j₁, h1r⟩).2; omega
      · simp only [h1r, ↓reduceDIte] at hval
        by_cases h2 : j₂ ∈ low
        · simp only [h2, ↓reduceDIte] at hval
          have := (hlow_unique j₂ h2).choose_spec.1.1; omega
        · simp only [h2, ↓reduceDIte] at hval
          by_cases h2r : j₂ ∈ L (r - 1)
          · simp only [h2r, ↓reduceDIte] at hval
            have := (eLr ⟨j₂, h2r⟩).2; omega
          · simp only [h2r, ↓reduceDIte] at hval
            have hfeq : eZ ⟨j₁, hZ_mem h1 h1r⟩ = eZ ⟨j₂, hZ_mem h2 h2r⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (eZ.injective hfeq)
  let σ : Equiv.Perm (Fin S.length) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
  let P1 : List (ZMod (2 ^ r)) := (List.range (r - 1)).map fun t ↦ ((2 ^ t : ℕ) : ZMod (2 ^ r))
  let P2 : List (ZMod (2 ^ r)) := List.replicate m ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r))
  let P3 : List (ZMod (2 ^ r)) := List.replicate (2 ^ r - m) (0 : ZMod (2 ^ r))
  have hP1len : P1.length = r - 1 := by simp [P1]
  have hP2len : P2.length = m := List.length_replicate
  have hunit_match : ∀ j : Fin S.length,
      ∃ a : (ZMod (2 ^ r))ˣ, C[(σ j).cast hlen_eq] = (a : ZMod (2 ^ r)) * S[j] := by
    intro j
    have hσj : (σ j).1 = (φ j).1 := rfl
    dsimp only [φ] at hσj
    split_ifs at hσj with hj hjr
    · set i := (hlow_unique j hj).choose
      have hi_lt : i < r - 1 := (hlow_unique j hj).choose_spec.1.1
      have hji : j ∈ L i := (hlow_unique j hj).choose_spec.1.2
      have hji' := (Finset.mem_filter.mp hji).2
      obtain ⟨u, hu⟩ := exists_unit_mul_pow_two_of_layer S[j] hji'.1 hji'.2
      have hσj_eq : ((σ j).cast hlen_eq).1 = i := hσj
      have hlt1 : ((σ j).cast hlen_eq).1 < P1.length := by rw [hσj_eq, hP1len]; exact hi_lt
      have hlt12 : ((σ j).cast hlen_eq).1 < (P1 ++ P2).length := by
        rw [List.length_append]; omega
      have hCget : C[(σ j).cast hlen_eq] = ((2 ^ i : ℕ) : ZMod (2 ^ r)) := by
        change (P1 ++ P2 ++ P3)[((σ j).cast hlen_eq).1] = _
        rw [List.getElem_append_left hlt12, List.getElem_append_left hlt1]
        simp only [P1, List.getElem_map, List.getElem_range]
        congr 2
      refine ⟨u⁻¹, ?_⟩
      rw [hCget, hu, ← mul_assoc, Units.inv_mul, one_mul]
    · have hjr' := (Finset.mem_filter.mp hjr).2
      obtain ⟨u, hu⟩ := exists_unit_mul_pow_two_of_layer S[j] hjr'.1 hjr'.2
      have hσj_eq : ((σ j).cast hlen_eq).1 = (r - 1) + (eLr ⟨j, hjr⟩).1 := hσj
      have hge1 : P1.length ≤ ((σ j).cast hlen_eq).1 := by rw [hσj_eq, hP1len]; omega
      have hlt12 : ((σ j).cast hlen_eq).1 < (P1 ++ P2).length := by
        rw [List.length_append, hP1len, hP2len, hσj_eq]
        exact Nat.add_lt_add_left (eLr ⟨j, hjr⟩).2 (r - 1)
      have hCget : C[(σ j).cast hlen_eq] = ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
        change (P1 ++ P2 ++ P3)[((σ j).cast hlen_eq).1] = _
        rw [List.getElem_append_left hlt12, List.getElem_append_right hge1]
        exact List.eq_of_mem_replicate (List.getElem_mem _)
      refine ⟨u⁻¹, ?_⟩
      rw [hCget, hu, ← mul_assoc, Units.inv_mul, one_mul]
    · have hjtop : j ∈ topU := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hdiv_r : 2 ^ r ∣ S[j].val := by
        by_contra hnd
        exact hjr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htopU_div j hjtop,
          by rwa [Nat.sub_add_cancel hr]⟩)
      have hSj0 : S[j] = 0 := zmod_pow_two_eq_zero_of_dvd hdiv_r
      have hσj_eq : ((σ j).cast hlen_eq).1 = (r - 1) + m + (eZ ⟨j, hZ_mem hj hjr⟩).1 := hσj
      have hge12 : (P1 ++ P2).length ≤ ((σ j).cast hlen_eq).1 := by
        rw [List.length_append, hP1len, hP2len, hσj_eq]; omega
      have hCget : C[(σ j).cast hlen_eq] = 0 := by
        change (P1 ++ P2 ++ P3)[((σ j).cast hlen_eq).1] = _
        rw [List.getElem_append_right hge12]
        exact List.eq_of_mem_replicate (List.getElem_mem _)
      refine ⟨1, ?_⟩
      rw [hCget, hSj0, mul_zero]
  choose a ha using hunit_match
  refine areEquiv_iff.mpr ⟨hlen_eq, 1, σ, fun j ↦ ⟨a j, trivial⟩, fun j ↦ ?_⟩
  simpa using ha j

/-- For `r ≥ 1`, a sequence `S` in `ZMod (2 ^ r)` is `E`-extremal for `U(2 ^ r)` if and only if
there exists an odd `m < 2 ^ r` such that `S` is `U(2 ^ r)`-equivalent to
`eExtremalCanonical r m`. -/
theorem isEExtremal_pow_two_iff {r : ℕ} (hr : 1 ≤ r) (S : List (ZMod (2 ^ r))) :
    IsEExtremal (2 ^ r) (ZMod.unitPowSet (2 ^ r) 1) S ↔
      ∃ m : ℕ, Odd m ∧ m < 2 ^ r ∧ AreEquiv (2 ^ r) ⊤ S (eExtremalCanonical r m) :=
  ⟨areEquiv_canonical_of_isEExtremal hr,
   fun ⟨_, hm_odd, hm_lt, heq⟩ ↦ isEExtremal_of_areEquiv_canonical hr hm_odd hm_lt heq⟩

end EExtremalPowTwo

/-! ### 4. Explicit Classification of $E$-Extremal Sequences in $\mathbb Z_8$ -/

section ZMod8EExtremal

/-- A sequence `S` in `ZMod 8` is `E`-extremal for `U(8)` if and only if it is `U(8)`-equivalent
to one of the four length-10 canonical sequences `(1, 2, 4, 0, ..., 0)`,
`(1, 2, 4, 4, 4, 0, ..., 0)`, `(1, 2, 4, 4, 4, 4, 4, 0, 0, 0)`, or
`(1, 2, 4, 4, 4, 4, 4, 4, 4, 0)`. -/
theorem isEExtremal_eight_iff (S : List (ZMod 8)) :
    IsEExtremal 8 (ZMod.unitPowSet 8 1) S ↔
      AreEquiv 8 ⊤ S [1, 2, 4, 0, 0, 0, 0, 0, 0, 0] ∨
      AreEquiv 8 ⊤ S [1, 2, 4, 4, 4, 0, 0, 0, 0, 0] ∨
      AreEquiv 8 ⊤ S [1, 2, 4, 4, 4, 4, 4, 0, 0, 0] ∨
      AreEquiv 8 ⊤ S [1, 2, 4, 4, 4, 4, 4, 4, 4, 0] := by
  have h1 : eExtremalCanonical 3 1 = [1, 2, 4, 0, 0, 0, 0, 0, 0, 0] := by decide
  have h3 : eExtremalCanonical 3 3 = [1, 2, 4, 4, 4, 0, 0, 0, 0, 0] := by decide
  have h5 : eExtremalCanonical 3 5 = [1, 2, 4, 4, 4, 4, 4, 0, 0, 0] := by decide
  have h7 : eExtremalCanonical 3 7 = [1, 2, 4, 4, 4, 4, 4, 4, 4, 0] := by decide
  refine (isEExtremal_pow_two_iff (r := 3) (by omega) S).trans ?_
  constructor
  · rintro ⟨m, hm_odd, hm_lt, heq⟩
    have hm_cases : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
      rcases hm_odd with ⟨k, rfl⟩
      omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · exact Or.inl (h1 ▸ heq)
    · exact Or.inr (Or.inl (h3 ▸ heq))
    · exact Or.inr (Or.inr (Or.inl (h5 ▸ heq)))
    · exact Or.inr (Or.inr (Or.inr (h7 ▸ heq)))
  · rintro (h | h | h | h)
    · exact ⟨1, ⟨0, rfl⟩, by decide, h1.symm ▸ h⟩
    · exact ⟨3, ⟨1, rfl⟩, by decide, h3.symm ▸ h⟩
    · exact ⟨5, ⟨2, rfl⟩, by decide, h5.symm ▸ h⟩
    · exact ⟨7, ⟨3, rfl⟩, by decide, h7.symm ▸ h⟩

end ZMod8EExtremal

end Papers.arxiv_2203_02665
