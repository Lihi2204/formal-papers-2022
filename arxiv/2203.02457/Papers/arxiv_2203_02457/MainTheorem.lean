module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02457.BaseCases
public import Papers.arxiv_2203_02457.PhiMap
public import Papers.arxiv_2203_02457.Replacement

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise

/-!
# General $\phi_p$ Nim-Set Correspondence and Arithmetic-Periodicity of `{1, 2 * c}`

This module completes the joint strong induction establishing the $\phi_p$ nim-set correspondence
and single-pile Grundy reduction from $\mathcal{C} = \{1, 2c\}$ ($c \ge 3$) to
$\mathcal{C} = \{1, 6\}$, together with the main arithmetic-periodicity theorem for all
$\mathcal{C} = \{1, 2c\}$ ($c \ge 2$), under standard Lean axioms.

## Main declarations

- **Section 5 correspondence (`3 ≤ c`)**: `cutGrundy_eq_cutGrundy_one_six_phiMap_one`,
  `nimSet_phiMap_eq`, `nimSet_add_sub_one_eq_phiMap`.
- **Section 5 intermediate claims**: `nimSet_two_eq_image_xor_one`,
  `nimSet_three_eq_image_xor_one`, `nimSet_two_mul_add_one_eq_nimSet_seven`,
  `nimSet_two_firstPeriod_eq_phiMap_one`.
- **Main target and arithmetic-periodicity (`2 ≤ c`)**: `cutGrundy_one_two_mul_eq_targetNimSeq`,
  `isArithPeriodicWith_cutGrundy_one_two_mul`, `isArithPeriodic_cutGrundy_one_two_mul`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 2, Theorem 3: `cutGrundy_one_two_mul_eq_targetNimSeq`,
    `isArithPeriodicWith_cutGrundy_one_two_mul`, `isArithPeriodic_cutGrundy_one_two_mul`.
  - Section 5, Theorem 15 and Claim `(a)`–`(b)`:
    `cutGrundy_eq_cutGrundy_one_six_phiMap_one`, `nimSet_two_mul_add_one_eq_nimSet_seven`,
    `nimSet_two_firstPeriod_eq_phiMap_one`.
  - Section 5, Lemma 16 and Case 1 Claim: `nimSet_phiMap_eq`,
    `nimSet_add_sub_one_eq_phiMap`, `nimSet_two_eq_image_xor_one`, `nimSet_three_eq_image_xor_one`.

## Formalization Notes

None (uses `exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le` from
`Replacement.lean` in the $p = 4$ case of Lemma 16; see `Replacement.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Block Floor/Ceiling Formulas, Right-Inverse Lift, and Case $p \in \{2, 3\}$ -/

private def targetOptVal (c : ℕ) (O : List ℕ) : ℕ := (O.map (targetNimSeq c)).foldr (· ^^^ ·) 0

@[simp] private lemma targetOptVal_nil (c : ℕ) : targetOptVal c [] = 0 := rfl

@[simp] private lemma targetOptVal_cons (c h : ℕ) (O : List ℕ) :
    targetOptVal c (h :: O) = targetNimSeq c h ^^^ targetOptVal c O := rfl

@[simp] private lemma targetOptVal_append (c : ℕ) (O₁ O₂ : List ℕ) :
    targetOptVal c (O₁ ++ O₂) = targetOptVal c O₁ ^^^ targetOptVal c O₂ := by
  induction O₁ with
  | nil => simp
  | cons a O₁ ih => simp only [List.cons_append, targetOptVal_cons, ih, Nat.xor_assoc]

private lemma targetOptVal_perm {c : ℕ} {O₁ O₂ : List ℕ} (hp : O₁.Perm O₂) :
    targetOptVal c O₁ = targetOptVal c O₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [targetOptVal_cons, ← Nat.xor_assoc, Nat.xor_comm (targetNimSeq c y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma optionNimVal_eq_targetOptVal_of_two {c n N p : ℕ} {O : List ℕ}
    (hp : 2 ≤ p) (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n - 1 ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_congr_on fun x hx ↦
    hG x (hO.one_le hx) (le_trans (Nat.le_sub_one_of_lt (hO.lt_of_mem hp hx)) hnN)

private lemma optionNimVal_eq_targetOptVal_of_four {c n : ℕ} {O : List ℕ}
    (hG : ∀ m, 1 ≤ m → m ≤ n - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n 4) : optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_congr_on fun x hx ↦ hG x (hO.one_le hx) (by have := hO.le_of_mem hx; omega)

private lemma mul_two_c_add_mod {c q r : ℕ} (hr : r < 2 * c) :
    (2 * c * q + r) % (2 * c) = r := by
  rw [show 2 * c * q + r = r + q * (2 * c) by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private lemma twelve_block_split (c : ℕ) {n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    ∃ k b r, b < 6 ∧ 1 ≤ r ∧ r ≤ 2 * c ∧ n = k * (12 * c) + (2 * c * b + r) := by
  let q := (n - 1) / (2 * c); let r := (n - 1) % (2 * c) + 1
  have hr2 : r ≤ 2 * c := by
    dsimp only [r]; have := Nat.mod_lt (n - 1) (by omega : 0 < 2 * c); omega
  have hnq : n = 2 * c * q + r := by
    dsimp only [q, r]; have := Nat.div_add_mod (n - 1) (2 * c); omega
  refine ⟨q / 6, q % 6, r, Nat.mod_lt _ (by decide), by omega, hr2, ?_⟩
  have := Nat.div_add_mod q 6; nlinarith

private lemma inFloor_twelve_block {c k b r : ℕ} (hc : 2 ≤ c) (hb : b < 6)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    inFloor c (k * (12 * c) + (2 * c * b + r)) =
      k * (12 * c) + (2 * c * b + if b = 2 ∧ 2 ≤ r then 2 else 1) := by
  set x := inFloor c (k * (12 * c) + (2 * c * b + r))
  obtain ⟨hh_in, hh_le, hh_max⟩ :=
    inFloor_spec hc (h := k * (12 * c) + (2 * c * b + r)) (by omega)
  change IsInnumber c x at hh_in; change x ≤ k * (12 * c) + (2 * c * b + r) at hh_le
  have hbr_hi : 2 * c * b + r ≤ 12 * c := by nlinarith
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hr_ge2⟩
    have hf_in : IsInnumber c (k * (12 * c) + (2 * c * 2 + 2)) :=
      (isInnumber_mul_twelve_add (by omega)).mpr
        ((isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (by omega))
    refine le_antisymm ?_ (hh_max _ hf_in (by omega)); by_contra hgt
    have hm_pos : 1 ≤ x - k * (12 * c) := by omega
    rw [show x = k * (12 * c) + (x - k * (12 * c)) by omega] at hh_in
    have := (isInnumber_iff_mem_firstPeriod hc hm_pos (by omega)).mp
      ((isInnumber_mul_twelve_add hm_pos).mp hh_in); omega
  · have hf_in : IsInnumber c (k * (12 * c) + (2 * c * b + 1)) := by
      refine (isInnumber_mul_twelve_add (by omega)).mpr
        ((isInnumber_iff_mem_firstPeriod hc (by omega) (by nlinarith)).mpr ?_)
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine le_antisymm ?_ (hh_max _ hf_in (by omega)); by_contra hgt
    have hm_pos : 1 ≤ x - k * (12 * c) := by omega
    rw [show x = k * (12 * c) + (x - k * (12 * c)) by omega] at hh_in
    have := (isInnumber_iff_mem_firstPeriod hc hm_pos (by omega)).mp
      ((isInnumber_mul_twelve_add hm_pos).mp hh_in)
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma outCeil_twelve_block {c k b r : ℕ} (hc : 2 ≤ c) (hb : b < 6)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    outCeil c (k * (12 * c) + (2 * c * b + r)) =
      k * (12 * c) + (2 * c * b + if b = 2 ∧ r = 1 then 1 else 2 * c) := by
  set x := outCeil c (k * (12 * c) + (2 * c * b + r))
  obtain ⟨hh_out, hh_ge, hh_min⟩ :=
    outCeil_spec hc (h := k * (12 * c) + (2 * c * b + r)) (by omega)
  change IsOutnumber c x at hh_out; change k * (12 * c) + (2 * c * b + r) ≤ x at hh_ge
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    have hu_out : IsOutnumber c (k * (12 * c) + (2 * c * 2 + 1)) :=
      (isOutnumber_mul_twelve_add (by omega)).mpr
        ((isOutnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (by omega))
    exact le_antisymm (hh_min _ hu_out le_rfl) hh_ge
  · have ht_hi : 2 * c * b + 2 * c ≤ 12 * c := by nlinarith
    have hu_out : IsOutnumber c (k * (12 * c) + (2 * c * b + 2 * c)) := by
      refine (isOutnumber_mul_twelve_add (by omega)).mpr
        ((isOutnumber_iff_mem_firstPeriod hc (by omega) ht_hi).mpr ?_)
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine le_antisymm (hh_min _ hu_out (by omega)) ?_; by_contra hlt
    have hm_pos : 1 ≤ x - k * (12 * c) := by omega
    rw [show x = k * (12 * c) + (x - k * (12 * c)) by omega] at hh_out
    have := (isOutnumber_iff_mem_firstPeriod hc hm_pos (by omega)).mp
      ((isOutnumber_mul_twelve_add hm_pos).mp hh_out)
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma phiMap_one_twelve_block {c k b r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    phiMap c 1 (k * (12 * c) + (2 * c * b + r)) = k * 36 + (6 * b + remMap c r) := by
  have hmul : 2 * c * (6 * k + b) = k * (12 * c) + 2 * c * b := by ring
  rw [show k * (12 * c) + (2 * c * b + r) = 2 * c * (6 * k + b) + r + 1 - 1 by omega,
    phiMap_mul_add le_rfl hr1 hr2]; omega

private lemma inFloor_three_phiMap_one {c h : ℕ} (hc : 3 ≤ c) (hh : 1 ≤ h) :
    inFloor 3 (phiMap c 1 h) = phiMap c 1 (inFloor c h) := by
  obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hh
  have hrb := remMap_bounds c r
  have h2iff : 2 ≤ remMap c r ↔ 2 ≤ r := by have := remMap_eq_one_iff hc hr1 hr2; omega
  rw [phiMap_one_twelve_block hr1 hr2,
    show k * 36 + (6 * b + remMap c r) = k * (12 * 3) + (2 * 3 * b + remMap c r) by ring,
    inFloor_twelve_block (by decide) hb hrb.1 hrb.2, inFloor_twelve_block (by omega) hb hr1 hr2]
  simp only [h2iff]; split_ifs
  · rw [phiMap_one_twelve_block (by decide) (by omega), remMap_two]
  · rw [phiMap_one_twelve_block le_rfl (by omega), remMap_one]

private lemma outCeil_three_phiMap_one {c h : ℕ} (hc : 3 ≤ c) (hh : 1 ≤ h) :
    outCeil 3 (phiMap c 1 h) = phiMap c 1 (outCeil c h) := by
  obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hh
  have hrb := remMap_bounds c r
  rw [phiMap_one_twelve_block hr1 hr2,
    show k * 36 + (6 * b + remMap c r) = k * (12 * 3) + (2 * 3 * b + remMap c r) by ring,
    outCeil_twelve_block (by decide) hb hrb.1 hrb.2, outCeil_twelve_block (by omega) hb hr1 hr2]
  simp only [remMap_eq_one_iff hc hr1 hr2]; split_ifs
  · rw [phiMap_one_twelve_block le_rfl (by omega), remMap_one]
  · rw [phiMap_one_twelve_block (by omega) le_rfl, remMap_two_mul hc]

private lemma phiMap_one_innumber_mod_six {c x : ℕ} (hc : 3 ≤ c) (hx : IsInnumber c x) :
    phiMap c 1 x % 6 = x % (2 * c) ∧
      (x % (2 * c) = 2 → phiMap c 1 (x - 1) = phiMap c 1 x - 1) := by
  obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hx.1
  have hin := (isInnumber_iff_mem_firstPeriod (by omega) (by omega) (by nlinarith)).mp
    ((isInnumber_mul_twelve_add (by omega)).mp hx)
  have hr12 : r = 1 ∨ r = 2 := by
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hmod_c : (k * (12 * c) + (2 * c * b + r)) % (2 * c) = r := by
    rw [show k * (12 * c) + (2 * c * b + r) = 2 * c * (6 * k + b) + r by ring,
      mul_two_c_add_mod (by omega)]
  rw [phiMap_one_twelve_block hr1 hr2, hmod_c]
  rcases hr12 with rfl | rfl
  · rw [remMap_one, show k * 36 + (6 * b + 1) = 1 + (6 * k + b) * 6 by ring,
      Nat.add_mul_mod_self_right]; exact ⟨rfl, fun h ↦ by omega⟩
  · rw [remMap_two]
    refine ⟨by rw [show k * 36 + (6 * b + 2) = 2 + (6 * k + b) * 6 by ring,
        Nat.add_mul_mod_self_right], fun _ ↦ ?_⟩
    rw [show k * (12 * c) + (2 * c * b + 2) - 1 = k * (12 * c) + (2 * c * b + 1) by omega,
      phiMap_one_twelve_block le_rfl (by omega), remMap_one]; omega

private lemma partFloor_three_map_phiMap_one {c : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hpos : ∀ h ∈ O, 1 ≤ h) :
    partFloor 3 (O.map (phiMap c 1)) = (partFloor c O).map (phiMap c 1) := by
  have hmap : (O.map (phiMap c 1)).map (inFloor 3) = (O.map (inFloor c)).map (phiMap c 1) := by
    simp only [List.map_map]
    exact List.map_congr_left fun h hh ↦ inFloor_three_phiMap_one hc (hpos h hh)
  have hin_fl := List.forall_mem_map.mpr fun h hh ↦ (inFloor_spec (c := c) (by omega) (hpos h hh)).1
  rw [partFloor_def, partFloor_def, hmap]
  rcases hm : O.map (inFloor c) with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tl⟩⟩⟩⟩ <;> try rfl
  have ha := phiMap_one_innumber_mod_six hc (hin_fl a (by rw [hm]; simp))
  have hb := phiMap_one_innumber_mod_six hc (hin_fl b (by rw [hm]; simp))
  have hd := phiMap_one_innumber_mod_six hc (hin_fl d (by rw [hm]; simp))
  simp only [List.map_cons, List.map_nil, show 2 * 3 = 6 from rfl, ha.1, hb.1, hd.1]
  split_ifs with hcond
  · simp only [List.map_cons, List.map_nil, ha.2 hcond.1, hb.2 hcond.2.1]
  · simp

private lemma partCeil_three_map_phiMap_one {c : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hpos : ∀ h ∈ O, 1 ≤ h) :
    partCeil 3 (O.map (phiMap c 1)) = (partCeil c O).map (phiMap c 1) := by
  rw [partCeil_def, partCeil_def, List.map_map, List.map_map]
  exact List.map_congr_left fun h hh ↦ outCeil_three_phiMap_one hc (hpos h hh)

private def remInv (c : ℕ) : ℕ → ℕ
  | 5 => 2 * c - 1
  | 6 => 2 * c
  | t => t

private def phiOneInv (c g : ℕ) : ℕ := 2 * c * ((g - 1) / 6) + remInv c ((g - 1) % 6 + 1)

private lemma remInv_spec {c : ℕ} (hc : 3 ≤ c) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ 6 →
      1 ≤ remInv c t ∧ remInv c t ≤ 2 * c ∧ remMap c (remInv c t) = t ∧
        remInv c t % 2 = t % 2 ∧ (remInv c t = 1 ↔ t = 1) ∧ (2 ≤ remInv c t ↔ 2 ≤ t)
  | 0, ht1, _ => by omega
  | 1, _, _ => by
    rw [show remInv c 1 = 1 from rfl]
    exact ⟨le_rfl, by omega, remMap_one c, rfl, Iff.rfl, by decide⟩
  | 2, _, _ => by
    rw [show remInv c 2 = 2 from rfl]
    exact ⟨by decide, by omega, remMap_two c, rfl, by decide, Iff.rfl⟩
  | 3, _, _ => by
    rw [show remInv c 3 = 3 from rfl]
    exact ⟨by decide, by omega, remMap_odd_of_gt_two (by decide) (by omega) rfl, rfl,
      by decide, by decide⟩
  | 4, _, _ => by
    rw [show remInv c 4 = 4 from rfl]
    exact ⟨by decide, by omega, remMap_even_of_gt_two (by decide) (by omega) rfl, rfl,
      by decide, by decide⟩
  | 5, _, _ => by
    rw [show remInv c 5 = 2 * c - 1 from rfl]
    exact ⟨by omega, by omega, remMap_two_mul_sub_one hc, by omega, by omega, by omega⟩
  | 6, _, _ => by
    rw [show remInv c 6 = 2 * c from rfl]
    exact ⟨by omega, le_rfl, remMap_two_mul hc, by omega, by omega, by omega⟩
  | _ + 7, _, ht2 => by omega

private lemma phiOneInv_twelve_block {c k b t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 6) :
    phiOneInv c (k * 36 + (6 * b + t)) = k * (12 * c) + (2 * c * b + remInv c t) := by
  unfold phiOneInv
  have harg : k * 36 + (6 * b + t) - 1 = (t - 1) + (6 * k + b) * 6 := by omega
  have hlt : t - 1 < 6 := by omega
  rw [harg, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel ht1]; ring

private lemma phiOneInv_spec {c g : ℕ} (hc : 3 ≤ c) (hg : 1 ≤ g) :
    1 ≤ phiOneInv c g ∧ phiMap c 1 (phiOneInv c g) = g ∧ phiOneInv c g % 2 = g % 2 ∧
      inFloor c (phiOneInv c g) = phiOneInv c (inFloor 3 g) ∧
      outCeil c (phiOneInv c g) = phiOneInv c (outCeil 3 g) := by
  obtain ⟨k, b, t, hb, ht1, ht2, hg_eq⟩ := twelve_block_split 3 (by decide) hg
  rw [show k * (12 * 3) + (2 * 3 * b + t) = k * 36 + (6 * b + t) by ring] at hg_eq; subst hg_eq
  obtain ⟨hri1, hri2, hrm, hpar, h1iff, h2iff⟩ := remInv_spec hc ht1 ht2
  rw [phiOneInv_twelve_block ht1 ht2]
  refine ⟨by omega, by rw [phiMap_one_twelve_block hri1 hri2, hrm], ?_, ?_, ?_⟩
  · rw [show k * (12 * c) + (2 * c * b + remInv c t) = remInv c t + 2 * (6 * c * k + c * b) by ring,
      show k * 36 + (6 * b + t) = t + 2 * (18 * k + 3 * b) by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hpar]
  · rw [show k * 36 + (6 * b + t) = k * (12 * 3) + (2 * 3 * b + t) by ring,
      inFloor_twelve_block (by decide) hb ht1 ht2, inFloor_twelve_block (by omega) hb hri1 hri2]
    simp only [h2iff]; split_ifs
    · rw [show k * (12 * 3) + (2 * 3 * b + 2) = k * 36 + (6 * b + 2) by ring,
        phiOneInv_twelve_block (by decide) (by decide)]; rfl
    · rw [show k * (12 * 3) + (2 * 3 * b + 1) = k * 36 + (6 * b + 1) by ring,
        phiOneInv_twelve_block le_rfl (by decide)]; rfl
  · rw [show k * 36 + (6 * b + t) = k * (12 * 3) + (2 * 3 * b + t) by ring,
      outCeil_twelve_block (by decide) hb ht1 ht2, outCeil_twelve_block (by omega) hb hri1 hri2]
    simp only [h1iff]; split_ifs
    · rw [show k * (12 * 3) + (2 * 3 * b + 1) = k * 36 + (6 * b + 1) by ring,
        phiOneInv_twelve_block le_rfl (by decide)]; rfl
    · rw [show k * (12 * 3) + (2 * 3 * b + 2 * 3) = k * 36 + (6 * b + 6) by ring,
        phiOneInv_twelve_block (by decide) le_rfl]; rfl

private lemma map_phiMap_one_phiOneInv {c : ℕ} (hc : 3 ≤ c) :
    ∀ {L : List ℕ}, (∀ g ∈ L, 1 ≤ g) → (L.map (phiOneInv c)).map (phiMap c 1) = L
  | [], _ => rfl
  | g :: L, hpos => by
    simp only [List.map_cons, (phiOneInv_spec hc (hpos g List.mem_cons_self)).2.1,
      map_phiMap_one_phiOneInv hc fun x hx ↦ hpos x (List.mem_cons_of_mem g hx)]

private lemma innumber_mod_two_mul_eq_two_spec {c a : ℕ} (ha : IsInnumber c a)
    (hmod : a % (2 * c) = 2) :
    a % (12 * c) = 4 * c + 2 ∧ a = (a / (12 * c)) * (12 * c) + (4 * c + 2) := by
  rcases ha.2 with h1 | h1
  · omega
  · have hdiv := Nat.div_add_mod a (12 * c); rw [h1] at hdiv; exact ⟨h1, by linarith⟩

private lemma isInnumber_sub_one_of_mod_two {c u : ℕ} (hc : 2 ≤ c) (hu : IsInnumber c u)
    (hu2 : u % (2 * c) = 2) :
    IsInnumber c (u - 1) ∧ (u - 1) % (2 * c) = 1 ∧ 1 ≤ u - 1 := by
  have hu_eq := (innumber_mod_two_mul_eq_two_spec hu hu2).2
  let qu := u / (12 * c)
  have h1 : u - 1 = qu * (12 * c) + (4 * c + 1) := by dsimp [qu]; omega
  refine ⟨?_, ?_, by omega⟩
  · rw [h1]; exact (isInnumber_mul_twelve_add (by omega)).mpr
      ((isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (.inr (.inr (.inl rfl))))
  · rw [h1, show qu * (12 * c) + (4 * c + 1) = 2 * c * (6 * qu + 2) + 1 by ring,
      mul_two_c_add_mod (by omega)]

private lemma phiOneInv_innumber_three_mod {c x : ℕ} (hc : 3 ≤ c) (hx : IsInnumber 3 x) :
    phiOneInv c x % (2 * c) = x % 6 ∧
      (x % 6 = 2 → phiOneInv c x - 1 = phiOneInv c (x - 1)) := by
  have hsp := phiOneInv_spec hc hx.1
  have hin_c : IsInnumber c (phiOneInv c x) :=
    (isInnumber_three_phiMap_one_iff hc hsp.1).mp (hsp.2.1.symm ▸ hx)
  obtain ⟨hmod, hsub⟩ := phiMap_one_innumber_mod_six hc hin_c
  rw [hsp.2.1] at hmod hsub
  refine ⟨hmod.symm, fun hx2 ↦ ?_⟩
  obtain ⟨hsub_in, _, hsub_pos⟩ :=
    isInnumber_sub_one_of_mod_two (by omega) hin_c (hmod.symm.trans hx2)
  have hin3_sub : IsInnumber 3 (x - 1) := by
    rw [← hsub (hmod.symm.trans hx2)]
    exact (isInnumber_three_phiMap_one_iff hc hsub_pos).mpr hsub_in
  have hsp_sub := phiOneInv_spec hc hin3_sub.1
  refine (phiMap_one_bijOn_innumbers hc).injOn hsub_in
    ((isInnumber_three_phiMap_one_iff hc hsp_sub.1).mp (hsp_sub.2.1.symm ▸ hin3_sub)) ?_
  rw [hsub (hmod.symm.trans hx2), hsp_sub.2.1]

private lemma partFloor_map_phiOneInv {c : ℕ} {O₆ : List ℕ} (hc : 3 ≤ c)
    (hpos : ∀ g ∈ O₆, 1 ≤ g) :
    partFloor c (O₆.map (phiOneInv c)) = (partFloor 3 O₆).map (phiOneInv c) := by
  have hmap : (O₆.map (phiOneInv c)).map (inFloor c) = (O₆.map (inFloor 3)).map (phiOneInv c) := by
    simp only [List.map_map]
    exact List.map_congr_left fun g hg ↦ (phiOneInv_spec hc (hpos g hg)).2.2.2.1
  have hin_fl :=
    List.forall_mem_map.mpr fun g hg ↦ (inFloor_spec (c := 3) (by decide) (hpos g hg)).1
  rw [partFloor_def, partFloor_def, hmap]
  rcases hm : O₆.map (inFloor 3) with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tl⟩⟩⟩⟩ <;> try rfl
  have ha := phiOneInv_innumber_three_mod hc (hin_fl a (by rw [hm]; simp))
  have hb := phiOneInv_innumber_three_mod hc (hin_fl b (by rw [hm]; simp))
  have hd := phiOneInv_innumber_three_mod hc (hin_fl d (by rw [hm]; simp))
  simp only [List.map_cons, List.map_nil, show 2 * 3 = 6 from rfl, ha.1, hb.1, hd.1]
  split_ifs with hcond
  · simp only [List.map_cons, List.map_nil, ha.2 hcond.1, hb.2 hcond.2.1]
  · simp

private lemma partCeil_map_phiOneInv {c : ℕ} {O₆ : List ℕ} (hc : 3 ≤ c)
    (hpos : ∀ g ∈ O₆, 1 ≤ g) :
    partCeil c (O₆.map (phiOneInv c)) = (partCeil 3 O₆).map (phiOneInv c) := by
  rw [partCeil_def, partCeil_def, List.map_map, List.map_map]
  exact List.map_congr_left fun g hg ↦ (phiOneInv_spec hc (hpos g hg)).2.2.2.2

private lemma sum_map_phiOneInv_mod_two {c : ℕ} (hc : 3 ≤ c) :
    ∀ {L : List ℕ}, (∀ g ∈ L, 1 ≤ g) → (L.map (phiOneInv c)).sum % 2 = L.sum % 2
  | [], _ => rfl
  | g :: L, hpos => by
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, (phiOneInv_spec hc (hpos g List.mem_cons_self)).2.2.1,
      sum_map_phiOneInv_mod_two hc fun x hx ↦ hpos x (List.mem_cons_of_mem g hx), ← Nat.add_mod]

private lemma innumber_decomp_two_mul {c x : ℕ} (hc : 2 ≤ c) (hx : IsInnumber c x) :
    ∃ q s, (s = 1 ∨ s = 2) ∧ x = 2 * c * q + s := by
  obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hx.1
  have hin := (isInnumber_iff_mem_firstPeriod hc (by omega) (by nlinarith)).mp
    ((isInnumber_mul_twelve_add (by omega)).mp hx)
  refine ⟨6 * k + b, r, ?_, by ring⟩
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma outnumber_decomp_two_mul {c x : ℕ} (hc : 2 ≤ c) (hx : IsOutnumber c x) :
    ∃ q t, (t = 0 ∨ t = 1) ∧ (t = 0 → 1 ≤ q) ∧ x = 2 * c * q + t := by
  obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hx.1
  have hout := (isOutnumber_iff_mem_firstPeriod hc (by omega) (by nlinarith)).mp
    ((isOutnumber_mul_twelve_add (by omega)).mp hx)
  have hcases : r = 2 * c ∨ (b = 2 ∧ r = 1) := by
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hcases with rfl | ⟨rfl, rfl⟩
  · exact ⟨6 * k + b + 1, 0, .inl rfl, fun _ ↦ by omega, by ring⟩
  · exact ⟨6 * k + 2, 1, .inr rfl, fun h ↦ by omega, by ring⟩

private lemma entering_list_sum_decomp {c : ℕ} (hc : 2 ≤ c) :
    ∀ {L : List ℕ}, IsEnteringPartition c L →
      ∃ Q R, L.sum = 2 * c * Q + R ∧ L.length ≤ R ∧ R ≤ 2 * L.length ∧
        (R = 2 * L.length → ∀ x ∈ L, x % (2 * c) = 2)
  | [], _ => ⟨0, 0, by simp, le_rfl, le_rfl, fun _ _ hx ↦ by simp at hx⟩
  | x :: L, hent => by
    obtain ⟨q, r, hr, hx_eq⟩ := innumber_decomp_two_mul hc (hent x List.mem_cons_self)
    obtain ⟨Q, R, hsum, hlo, hhi, hall⟩ :=
      entering_list_sum_decomp hc fun y hy ↦ hent y (List.mem_cons_of_mem x hy)
    refine ⟨q + Q, r + R, by rw [List.sum_cons, hx_eq, hsum]; ring,
      by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
    intro hmax y hy; simp only [List.length_cons] at hmax
    rcases List.mem_cons.mp hy with rfl | hyL
    · rw [hx_eq, show r = 2 by omega, mul_two_c_add_mod (by omega)]
    · exact hall (by omega) y hyL

private lemma exiting_list_sum_decomp {c : ℕ} (hc : 2 ≤ c) :
    ∀ {L : List ℕ}, IsExitingPartition c L →
      ∃ Q T, L.sum = 2 * c * Q + T ∧ T ≤ L.length ∧ (1 ≤ L.length → T = 0 → 1 ≤ Q)
  | [], _ => ⟨0, 0, by simp, le_rfl, fun h ↦ by simp at h⟩
  | x :: L, hext => by
    obtain ⟨q, t, ht, hq, hx_eq⟩ := outnumber_decomp_two_mul hc (hext x List.mem_cons_self)
    obtain ⟨Q, T, hsum, hT, _⟩ :=
      exiting_list_sum_decomp hc fun y hy ↦ hext y (List.mem_cons_of_mem x hy)
    refine ⟨q + Q, t + T, by rw [List.sum_cons, hx_eq, hsum]; ring,
      by simp only [List.length_cons]; omega, fun _ h0 ↦ ?_⟩
    have := hq (by omega); omega

private lemma partFloor_sum_le_of_phiMap_le {c p N : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hpN : p ≤ N) (hO : IsPartitionOf O O.sum p)
    (hphi : phiMap c p (partFloor c O).sum ≤ phiMap c p N) :
    (partFloor c O).sum ≤ N := by
  obtain ⟨kN, bN, sN, _, hs1, hs2, hN_eq⟩ := twelve_block_split c (by omega) (by omega : 1 ≤ N)
  let qN := 6 * kN + bN
  have hN_q : N = 2 * c * qN + sN := by rw [hN_eq]; dsimp [qN]; ring
  have hent := isEnteringPartition_partFloor (c := c) (by omega) hO
  have hfl_part := (isPartitionOf_partFloor (c := c) (by omega) hO).1
  obtain ⟨Q, R, hsum, hR_lo, hR_hi, hall⟩ := entering_list_sum_decomp (by omega) hent
  rw [hfl_part.length_eq] at hR_lo hR_hi hall
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
  · rw [hsum, phiMap_two_mul_add_of_le_five hc (by omega) (by omega) (by omega), hN_q,
      phiMap_two_mul_add_eq hc hs1 hs2 (by omega)] at hphi
    rw [hsum, hN_q]
    rcases eq_or_lt_of_le (by split_ifs at hphi <;> omega : Q ≤ qN) with rfl | hlt
    · split_ifs at hphi <;> omega
    · have := Nat.mul_le_mul_left (2 * c) hlt; nlinarith
  · have hR_le5 : R ≤ 5 := by
      by_contra hgt
      have h6 : ∀ x ∈ partFloor c O, x % (2 * c) = 2 := hall (by omega)
      have hin_map := List.forall_mem_map.mpr fun u hu ↦
        (inFloor_spec (c := c) (by omega) (hO.one_le hu)).1
      rw [partFloor_def] at h6
      have hlen_map : (O.map (inFloor c)).length = 3 := by simp [hO.length_eq]
      rcases hm : O.map (inFloor c) with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩ <;>
        rw [hm] at hlen_map <;> simp at hlen_map
      have ha_in := hin_map a (by rw [hm]; simp)
      rw [hm] at h6; dsimp only at h6; split_ifs at h6 with hcond
      · have h1 := (isInnumber_sub_one_of_mod_two (by omega) ha_in hcond.1).2.1
        have h2 := h6 (a - 1) (by simp); omega
      · exact hcond ⟨h6 a (by simp), h6 b (by simp), h6 d (by simp)⟩
    rw [hsum, phiMap_three_mul_add_of_le_six hc (by omega) (by omega) (by omega), hN_q,
      phiMap_three_mul_add_eq hc hs1 hs2 (by omega)] at hphi
    rw [hsum, hN_q]
    rcases eq_or_lt_of_le (by split_ifs at hphi <;> omega : Q ≤ qN) with rfl | hlt
    · split_ifs at hphi <;> omega
    · have := Nat.mul_le_mul_left (2 * c) hlt; nlinarith

private lemma le_partCeil_sum_of_phiMap_le {c p N : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hpN : p ≤ N) (hO : IsPartitionOf O O.sum p)
    (hphi : phiMap c p N ≤ phiMap c p (partCeil c O).sum) :
    N ≤ (partCeil c O).sum := by
  obtain ⟨kN, bN, sN, _, hs1, hs2, hN_eq⟩ := twelve_block_split c (by omega) (by omega : 1 ≤ N)
  let qN := 6 * kN + bN
  have hN_q : N = 2 * c * qN + sN := by rw [hN_eq]; dsimp [qN]; ring
  have hext := isExitingPartition_partCeil (c := c) (by omega) hO
  have hcl_part := (isPartitionOf_partCeil (c := c) (by omega) hO).1
  obtain ⟨Q, T, hsum, hTp, hQ1⟩ := exiting_list_sum_decomp (by omega) hext
  rw [hcl_part.length_eq] at hTp hQ1
  have hcl_ge_p : p ≤ 2 * c * Q + T := hsum ▸ hcl_part.le_sum
  rw [hsum, hN_q] at hphi ⊢
  by_cases hT0 : T = 0
  · subst hT0; have hQ_pos := hQ1 (by omega) rfl
    have hQ_sub : 2 * c * Q + 0 = 2 * c * (Q - 1) + 2 * c := by
      calc 2 * c * Q + 0 = 2 * c * (Q - 1 + 1) := by rw [Nat.sub_add_cancel hQ_pos, Nat.add_zero]
        _ = 2 * c * (Q - 1) + 2 * c := by ring
    rw [hQ_sub] at hphi ⊢
    rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
    · rw [phiMap_two_mul_add_two_mul hc, phiMap_two_mul_add_eq hc hs1 hs2 (by omega)] at hphi
      have := Nat.mul_le_mul_left (2 * c) (by split_ifs at hphi <;> omega : qN ≤ Q - 1); omega
    · rw [phiMap_three_mul_add_of_ge_five hc (by omega) le_rfl, Nat.mul_mod_right,
        phiMap_three_mul_add_eq hc hs1 hs2 (by omega)] at hphi
      have := Nat.mul_le_mul_left (2 * c) (by split_ifs at hphi <;> omega : qN ≤ Q - 1); omega
  · rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
    · rw [phiMap_two_mul_add_of_le_five hc (by omega) (by omega) hcl_ge_p,
        phiMap_two_mul_add_eq hc hs1 hs2 (by omega)] at hphi
      rcases eq_or_lt_of_le (by split_ifs at hphi <;> omega : qN ≤ Q) with rfl | hlt
      · split_ifs at hphi <;> omega
      · have := Nat.mul_le_mul_left (2 * c) hlt; nlinarith
    · rw [phiMap_three_mul_add_of_le_six hc (by omega) (by omega) hcl_ge_p,
        phiMap_three_mul_add_eq hc hs1 hs2 (by omega)] at hphi
      rcases eq_or_lt_of_le (by split_ifs at hphi <;> omega : qN ≤ Q) with rfl | hlt
      · split_ifs at hphi <;> omega
      · have := Nat.mul_le_mul_left (2 * c) hlt; nlinarith

private lemma not_isOutnumber_between_inFloor_outCeil {c h m : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h)
    (hlo : inFloor c h ≤ m) (hhi : m < outCeil c h) : ¬ IsOutnumber c m := by
  intro hout
  by_cases hhm : h ≤ m
  · have := (outCeil_spec hc hh).2.2 m hout hhm; omega
  · have hin : IsInnumber c (m + 1) := by
      obtain ⟨k, b, r, hb, hr1, hr2, rfl⟩ := twelve_block_split c (by omega) hout.1
      have hout_r := (isOutnumber_iff_mem_firstPeriod hc (by omega) (by nlinarith)).mp
        ((isOutnumber_mul_twelve_add (by omega)).mp hout)
      have hcases : r = 2 * c ∨ (b = 2 ∧ r = 1) := by
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rcases hcases with rfl | ⟨rfl, rfl⟩
      · by_cases hb5 : b = 5
        · subst hb5
          rw [show k * (12 * c) + (2 * c * 5 + 2 * c) + 1 = (k + 1) * (12 * c) + 1 by ring]
          exact (isInnumber_mul_twelve_add le_rfl).mpr (isInnumber_one hc)
        · have hb4 : b ≤ 4 := by omega
          rw [show k * (12 * c) + (2 * c * b + 2 * c) + 1 =
            k * (12 * c) + (2 * c * (b + 1) + 1) by ring]
          refine (isInnumber_mul_twelve_add (by omega)).mpr
            ((isInnumber_iff_mem_firstPeriod hc (by omega) (by nlinarith)).mpr ?_)
          rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with
            rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [show k * (12 * c) + (2 * c * 2 + 1) + 1 = k * (12 * c) + (4 * c + 2) by ring]
        exact (isInnumber_mul_twelve_add (by omega)).mpr
          ((isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr
            (.inr (.inr (.inr (.inl rfl)))))
    have := (inFloor_spec hc hh).2.2 (m + 1) hin (by omega); omega

private lemma targetNimSeq_between_inFloor_outCeil {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    ∀ {d : ℕ}, inFloor c h + d ≤ outCeil c h →
      targetNimSeq c (inFloor c h + d) =
        if d % 2 = 0 then targetNimSeq c (inFloor c h) else targetNimSeq c (inFloor c h) ^^^ 1
  | 0, _ => by simp
  | d + 1, hle => by
    have ih := targetNimSeq_between_inFloor_outCeil hc hh (d := d) (by omega)
    have ha1 := (inFloor_spec hc hh).1.1
    have hnot := not_isOutnumber_between_inFloor_outCeil hc hh (m := inFloor c h + d)
      (by omega) (by omega)
    rw [show inFloor c h + (d + 1) = (inFloor c h + d) + 1 by omega,
      (not_isInnumber_add_one_of_not_isOutnumber hc (by omega) hnot).2, ih]
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · rw [show (d + 1) % 2 = 1 by omega, hd]; simp
    · rw [show (d + 1) % 2 = 0 by omega, hd]; simp

private lemma xor_parity_combine (a b d₁ d₂ : ℕ) :
    (if d₁ % 2 = 0 then a else a ^^^ 1) ^^^ (if d₂ % 2 = 0 then b else b ^^^ 1) =
      if (d₁ + d₂) % 2 = 0 then a ^^^ b else (a ^^^ b) ^^^ 1 := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one d₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one d₂ with h2 | h2 <;> simp only [h1, h2]
  · simp
  · change a ^^^ (b ^^^ 1) = (a ^^^ b) ^^^ 1; ac_rfl
  · change (a ^^^ 1) ^^^ b = (a ^^^ b) ^^^ 1; ac_rfl
  · calc (a ^^^ 1) ^^^ (b ^^^ 1) = (a ^^^ b) ^^^ (1 ^^^ 1) := by ac_rfl
      _ = if (1 + 1) % 2 = 0 then a ^^^ b else (a ^^^ b) ^^^ 1 := by simp

private lemma eight_mul_add_xor {k₁ k₂ a b : ℕ} (ha : a < 8) (hb : b < 8) :
    (8 * k₁ + a) ^^^ (8 * k₂ + b) = 8 * (k₁ ^^^ k₂) + (a ^^^ b) := by
  simpa [show (2 ^ 3 : ℕ) = 8 by decide, Nat.mul_comm 8] using
    mul_two_pow_add_xor (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) (t := 3) ha hb

private lemma sum_le_of_forall₂_le :
    ∀ {A B : List ℕ}, List.Forall₂ (· ≤ ·) A B → A.sum ≤ B.sum
  | [], [], .nil => le_rfl
  | _ :: _, _ :: _, .cons _ htl => by
    simp only [List.sum_cons]; have := sum_le_of_forall₂_le htl; omega

private lemma forall₂_le_refl : ∀ L : List ℕ, List.Forall₂ (· ≤ ·) L L
  | [] => .nil
  | _ :: t => .cons le_rfl (forall₂_le_refl t)

private lemma forall₂_map_le {f g : ℕ → ℕ} :
    ∀ {L : List ℕ}, (∀ x ∈ L, f x ≤ g x) → List.Forall₂ (· ≤ ·) (L.map f) (L.map g)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self)
      (forall₂_map_le fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma targetOptVal_between_inFloor_outCeil {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O M : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
      List.Forall₂ (· ≤ ·) (O.map (inFloor c)) M →
      List.Forall₂ (· ≤ ·) M (O.map (outCeil c)) →
      targetOptVal c M =
        if (M.sum - (O.map (inFloor c)).sum) % 2 = 0 then targetOptVal c (O.map (inFloor c))
        else targetOptVal c (O.map (inFloor c)) ^^^ 1
  | [], [], _, _, _ => by simp
  | h :: O, x :: M, h1, hlo, hhi => by
    have hlo' := List.forall₂_cons.mp hlo; have hhi' := List.forall₂_cons.mp hhi
    have ih := targetOptVal_between_inFloor_outCeil hc
      (fun y hy ↦ h1 y (List.mem_cons_of_mem h hy)) hlo'.2 hhi'.2
    have hsum_le := sum_le_of_forall₂_le hlo'.2
    have hx := targetNimSeq_between_inFloor_outCeil hc (h1 h List.mem_cons_self)
      (d := x - inFloor c h) (by omega)
    rw [Nat.add_sub_cancel' hlo'.1] at hx
    simp only [List.map_cons, targetOptVal_cons, List.sum_cons, hx, ih]
    rw [show x + M.sum - (inFloor c h + (O.map (inFloor c)).sum) =
      (x - inFloor c h) + (M.sum - (O.map (inFloor c)).sum) by omega]
    exact xor_parity_combine _ _ _ _

private lemma targetOptVal_eq_map_inFloor {c : ℕ} (hc : 2 ≤ c) {O : List ℕ}
    (hO1 : ∀ h ∈ O, 1 ≤ h) :
    targetOptVal c O =
      if (O.sum - (O.map (inFloor c)).sum) % 2 = 0 then targetOptVal c (O.map (inFloor c))
      else targetOptVal c (O.map (inFloor c)) ^^^ 1 :=
  targetOptVal_between_inFloor_outCeil hc hO1
    (by simpa only [List.map_id] using
      forall₂_map_le (g := id) fun a ha ↦ (inFloor_spec hc (hO1 a ha)).2.1)
    (by simpa only [List.map_id] using
      forall₂_map_le (f := id) fun a ha ↦ (outCeil_spec hc (hO1 a ha)).2.1)

private lemma targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two {c a : ℕ} (hc : 2 ≤ c)
    (ha : IsInnumber c a) (hmod : a % (2 * c) = 2) :
    targetNimSeq c a = targetNimSeq c (a - 1) ^^^ 5 := by
  have hc1 : 1 ≤ c := by omega
  have h1 := (innumber_mod_two_mul_eq_two_spec ha hmod).2
  let q := a / (12 * c)
  have h2 : a - 1 = q * (12 * c) + (4 * c + 1) := by dsimp [q]; omega
  rw [h2, h1, targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_row2_pos hc1 le_rfl (by omega), targetNimSeq_four_mul_add_one hc1,
    show 5 - 1 % 2 = (1 ^^^ 5 : ℕ) by decide]
  simpa using (eight_mul_add_xor (k₁ := q) (k₂ := 0) (a := 1) (b := 5) (by decide)
    (by decide)).symm

private lemma targetOptVal_triple_add_sub_sub {c a b d : ℕ} (hc : 2 ≤ c)
    (ha : IsInnumber c a) (hb : IsInnumber c b) (hd : IsInnumber c d)
    (hma : a % (2 * c) = 2) (hmb : b % (2 * c) = 2) (hmd : d % (2 * c) = 2) :
    targetOptVal c [a + 1, b - 1, d - 1] = targetOptVal c [a, b, d] ^^^ 1 := by
  have hc1 : 1 ≤ c := by omega
  have ha0 := (innumber_mod_two_mul_eq_two_spec ha hma).2
  have hb0 := (innumber_mod_two_mul_eq_two_spec hb hmb).2
  have hd0 := (innumber_mod_two_mul_eq_two_spec hd hmd).2
  let q₁ := a / (12 * c); let q₂ := b / (12 * c); let q₃ := d / (12 * c)
  have ha1 : a + 1 = q₁ * (12 * c) + (4 * c + 3) := by dsimp [q₁]; omega
  have hb1 : b - 1 = q₂ * (12 * c) + (4 * c + 1) := by dsimp [q₂]; omega
  have hd1 : d - 1 = q₃ * (12 * c) + (4 * c + 1) := by dsimp [q₃]; omega
  simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
  rw [ha1, hb1, hd1, ha0, hb0, hd0]
  repeat rw [targetNimSeq_mul_twelve_add hc1 (by omega) (by omega)]
  rw [targetNimSeq_row2_pos hc1 (j := 2) (by decide) (by omega), targetNimSeq_four_mul_add_one hc1,
    targetNimSeq_row2_pos hc1 (j := 1) le_rfl (by omega),
    show 5 - 2 % 2 = 5 by decide, show 5 - 1 % 2 = 4 by decide,
    eight_mul_add_xor (k₁ := q₂) (k₂ := q₃) (by decide) (by decide),
    eight_mul_add_xor (k₁ := q₁) (k₂ := q₂ ^^^ q₃) (by decide) (by decide),
    eight_mul_add_xor (k₁ := q₂) (k₂ := q₃) (by decide) (by decide),
    eight_mul_add_xor (k₁ := q₁) (k₂ := q₂ ^^^ q₃) (by decide) (by decide)]
  simpa using (eight_mul_add_xor (k₁ := q₁ ^^^ (q₂ ^^^ q₃)) (k₂ := 0)
    (a := 4 ^^^ (4 ^^^ 4)) (b := 1) (by decide) (by decide)).symm

private lemma exists_list_between_sum_eq :
    ∀ {L₁ L₂ : List ℕ} {m : ℕ}, List.Forall₂ (· ≤ ·) L₁ L₂ → L₁.sum ≤ m → m ≤ L₂.sum →
      ∃ M : List ℕ, List.Forall₂ (· ≤ ·) L₁ M ∧ List.Forall₂ (· ≤ ·) M L₂ ∧ M.sum = m
  | [], [], 0, .nil, _, _ => ⟨[], .nil, .nil, rfl⟩
  | [], [], _ + 1, .nil, _, hhi => by simp at hhi
  | a :: t₁, b :: t₂, m, .cons hab htl, hlo, hhi => by
    simp only [List.sum_cons] at hlo hhi
    by_cases hm : m ≤ b + t₁.sum
    · exact ⟨(m - t₁.sum) :: t₁, .cons (by omega) (forall₂_le_refl t₁),
        .cons (by omega) htl, by simp only [List.sum_cons]; omega⟩
    · obtain ⟨M', hM'1, hM'2, hM'sum⟩ :=
        exists_list_between_sum_eq (m := m - b) htl (by omega) (by omega)
      exact ⟨b :: M', .cons hab hM'1, .cons le_rfl hM'2,
        by simp only [List.sum_cons, hM'sum]; omega⟩

private lemma forall₂_ge_one_of_le :
    ∀ {A M : List ℕ}, (∀ y ∈ A, 1 ≤ y) → List.Forall₂ (· ≤ ·) A M → ∀ x ∈ M, 1 ≤ x
  | [], [], _, .nil, _, hx => by simp at hx
  | a :: A, _ :: M, h1, .cons _ htl, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · have := h1 a List.mem_cons_self; omega
    · exact forall₂_ge_one_of_le (fun y hy ↦ h1 y (List.mem_cons_of_mem a hy)) htl z hz'

private lemma sum_map_inFloor_le {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) → (O.map (inFloor c)).sum ≤ O.sum
  | [], _ => le_rfl
  | a :: t, h1 => by
    simp only [List.map_cons, List.sum_cons]
    have := (inFloor_spec hc (h1 a List.mem_cons_self)).2.1
    have := sum_map_inFloor_le hc fun x hx ↦ h1 x (List.mem_cons_of_mem a hx); omega

private lemma exists_partition_targetOptVal_eq_of_between_floor_ceil {c n n' p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hlo : (partFloor c O).sum ≤ n')
    (hhi : n' ≤ (partCeil c O).sum) (hpar : n' % 2 = n % 2) :
    ∃ O', IsPartitionOf O' n' p ∧ targetOptVal c O' = targetOptVal c O := by
  have hmap_sum_le : (O.map (inFloor c)).sum ≤ n := hO.sum_eq ▸ sum_map_inFloor_le hc hO.2.1
  by_cases hmap : (O.map (inFloor c)).sum ≤ n'
  · have hfl_le_cl := forall₂_map_le fun a ha ↦ le_trans (inFloor_spec hc (hO.one_le ha)).2.1
      (outCeil_spec hc (hO.one_le ha)).2.1
    obtain ⟨M, hM1, hM2, hMsum⟩ := exists_list_between_sum_eq hfl_le_cl hmap (by
      rwa [partCeil_def] at hhi)
    refine ⟨M, ⟨by rw [← hM1.length_eq, List.length_map, hO.length_eq],
      forall₂_ge_one_of_le
        (List.forall_mem_map.mpr fun h hhO ↦ (inFloor_spec hc (hO.one_le hhO)).1.1) hM1,
      hMsum⟩, ?_⟩
    rw [targetOptVal_between_inFloor_outCeil hc hO.2.1 hM1 hM2,
      targetOptVal_eq_map_inFloor hc hO.2.1, hMsum, hO.sum_eq,
      show (n' - (O.map (inFloor c)).sum) % 2 = (n - (O.map (inFloor c)).sum) % 2 by omega]
  · have hlt : n' < (O.map (inFloor c)).sum := Nat.lt_of_not_ge hmap
    have hin_map := List.forall_mem_map.mpr fun h hhO ↦ (inFloor_spec hc (hO.one_le hhO)).1
    have hmap_len : (O.map (inFloor c)).length = p := by simp [hO.length_eq]
    have hO_eq_fl := hO.sum_eq ▸ targetOptVal_eq_map_inFloor hc hO.2.1
    rw [partFloor_def] at hlo
    rcases hm : O.map (inFloor c) with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩
    · rw [hm] at hlo hlt; simp at hlo hlt
    · rw [hm] at hlo hlt; simp at hlo hlt; omega
    · rw [hm] at hlo hlt; simp at hlo hlt; omega
    · rw [hm] at hlo hlt hmap_len hmap_sum_le hO_eq_fl; dsimp only at hlo
      split_ifs at hlo with hmod
      · have ha := hin_map a (by rw [hm]; simp); have hb := hin_map b (by rw [hm]; simp)
        have hd := hin_map d (by rw [hm]; simp)
        have ha_sp := (innumber_mod_two_mul_eq_two_spec ha hmod.1).2
        have hb_sp := (innumber_mod_two_mul_eq_two_spec hb hmod.2.1).2
        have hd_sp := (innumber_mod_two_mul_eq_two_spec hd hmod.2.2).2
        simp only [List.length_cons, List.length_nil] at hmap_len
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hlo hlt hmap_sum_le hO_eq_fl
        rcases hmap_len.symm with rfl
        rcases (by omega : n' = a - 1 + (b - 1 + d) ∨ n' = a + b + d - 1) with hn' | hn'
        · refine ⟨[a - 1, b - 1, d], ⟨rfl, fun x hx ↦ ?_,
            by simp only [List.sum_cons, List.sum_nil]; omega⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> omega
          · have hpar0 : (n - (a + (b + d))) % 2 = 0 := by omega
            rw [hO_eq_fl]; simp only [hpar0, ↓reduceIte, targetOptVal_cons, targetOptVal_nil,
              Nat.xor_zero, targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc ha hmod.1,
              targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc hb hmod.2.1]
            calc targetNimSeq c (a - 1) ^^^ (targetNimSeq c (b - 1) ^^^ targetNimSeq c d)
                = (targetNimSeq c (a - 1) ^^^ (targetNimSeq c (b - 1) ^^^ targetNimSeq c d)) ^^^
                    (5 ^^^ 5) := by simp
              _ = (targetNimSeq c (a - 1) ^^^ 5) ^^^
                    ((targetNimSeq c (b - 1) ^^^ 5) ^^^ targetNimSeq c d) := by ac_rfl
        · refine ⟨[a + 1, b - 1, d - 1], ⟨rfl, fun x hx ↦ ?_,
            by simp only [List.sum_cons, List.sum_nil]; omega⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> omega
          · have hpar1 : (n - (a + (b + d))) % 2 ≠ 0 := by omega
            rw [hO_eq_fl]; simp only [hpar1, ↓reduceIte]
            exact targetOptVal_triple_add_sub_sub hc ha hb hd hmod.1 hmod.2.1 hmod.2.2
      · simp at hlo hlt; omega
    · rw [hm] at hlo hlt; simp at hlo hlt; omega

private lemma sum_map_phiMap_one_mod_two {c : ℕ} (hc : 3 ≤ c) :
    ∀ {L : List ℕ}, (∀ h ∈ L, 1 ≤ h) → (L.map (phiMap c 1)).sum % 2 = L.sum % 2
  | [], _ => rfl
  | h :: L, hpos => by
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, phiMap_mod_two hc le_rfl (hpos h List.mem_cons_self),
      sum_map_phiMap_one_mod_two hc fun x hx ↦ hpos x (List.mem_cons_of_mem h hx), ← Nat.add_mod]

private lemma targetOptVal_three_map_phiMap_one {c : ℕ} (hc : 3 ≤ c) :
    ∀ {L : List ℕ}, (∀ h ∈ L, 1 ≤ h) → targetOptVal 3 (L.map (phiMap c 1)) = targetOptVal c L
  | [], _ => rfl
  | h :: L, hpos => by
    simp only [List.map_cons, targetOptVal_cons,
      targetNimSeq_three_phiMap_one hc (hpos h List.mem_cons_self),
      targetOptVal_three_map_phiMap_one hc fun x hx ↦ hpos x (List.mem_cons_of_mem h hx)]

private lemma targetOptVal_map_phiOneInv {c : ℕ} (hc : 3 ≤ c) :
    ∀ {L : List ℕ}, (∀ g ∈ L, 1 ≤ g) → targetOptVal c (L.map (phiOneInv c)) = targetOptVal 3 L
  | [], _ => rfl
  | g :: L, hpos => by
    have hsp := phiOneInv_spec hc (hpos g List.mem_cons_self)
    have hseq : targetNimSeq c (phiOneInv c g) = targetNimSeq 3 g := by
      rw [← targetNimSeq_three_phiMap_one hc hsp.1, hsp.2.1]
    simp only [List.map_cons, targetOptVal_cons, hseq,
      targetOptVal_map_phiOneInv hc fun x hx ↦ hpos x (List.mem_cons_of_mem g hx)]

private lemma nimSet_case_two_three_le {c p N : ℕ} (hc : 3 ≤ c) (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (hpN : p ≤ N) (hG : ∀ m, 1 ≤ m → m ≤ N - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m) :
    nimSet N p {1, 2 * c} = nimSet (phiMap c p N) p {1, 6} := by
  ext v; simp only [mem_nimSet_iff]; constructor
  · rintro ⟨O, hO, rfl⟩
    let Q := O.map (phiMap c 1)
    have hQ_pos : ∀ y ∈ Q, 1 ≤ y := List.forall_mem_map.mpr fun h _ ↦ phiMap_ge_part c le_rfl h
    have hQ : IsPartitionOf Q Q.sum p := ⟨by simp [Q, hO.length_eq], hQ_pos, rfl⟩
    have hfl_sum : (partFloor 3 Q).sum = phiMap c p (partFloor c O).sum := by
      rw [partFloor_three_map_phiMap_one hc hO.2.1]
      exact sum_phiMap_one_eq_phiMap_sum hc hp2 (by omega)
        (isPartitionOf_partFloor (c := c) (by omega) hO).1.length_eq
        (.inl (isEnteringPartition_partFloor (c := c) (by omega) hO)) (by omega)
    have hcl_sum : (partCeil 3 Q).sum = phiMap c p (partCeil c O).sum := by
      rw [partCeil_three_map_phiMap_one hc hO.2.1]
      exact sum_phiMap_one_eq_phiMap_sum hc hp2 (by omega)
        (isPartitionOf_partCeil (c := c) (by omega) hO).1.length_eq
        (.inr (isExitingPartition_partCeil (c := c) (by omega) hO)) (by omega)
    obtain ⟨hlo_phi, hhi_phi⟩ := phiMap_partFloor_le_and_le_partCeil hc (by omega) hp3 hO
    have hpar : (phiMap c p N) % 2 = Q.sum % 2 := by
      rw [phiMap_mod_two hc (by omega) hpN, sum_map_phiMap_one_mod_two hc hO.2.1, hO.sum_eq]
    obtain ⟨R, hR, hRval⟩ :=
      exists_partition_optionNimVal_eq_of_between_floor_ceil_le (c := 3) (by decide)
        (fun _ hm _ ↦ cutGrundy_one_six_eq_targetNimSeq hm) hQ (by omega) (by omega) hpar
    refine ⟨R, hR, ?_⟩
    rw [hRval, optionNimVal_congr_on fun y hy ↦ cutGrundy_one_six_eq_targetNimSeq (hQ_pos y hy),
      show (Q.map (targetNimSeq 3)).foldr (· ^^^ ·) 0 = targetOptVal 3 Q from rfl,
      targetOptVal_three_map_phiMap_one hc hO.2.1,
      optionNimVal_eq_targetOptVal_of_two hp2 hG hO le_rfl]
  · rintro ⟨O₆, hO₆, rfl⟩
    let O_lift := O₆.map (phiOneInv c)
    have hlift_pos := List.forall_mem_map.mpr fun g hg ↦ (phiOneInv_spec hc (hO₆.one_le hg)).1
    have hlift : IsPartitionOf O_lift O_lift.sum p :=
      ⟨by simp [O_lift, hO₆.length_eq], hlift_pos, rfl⟩
    have hfl6_ent := isEnteringPartition_partFloor (c := 3) (by decide) hO₆
    have hcl6_ext := isExitingPartition_partCeil (c := 3) (by decide) hO₆
    have hfl_phi : phiMap c p (partFloor c O_lift).sum = (partFloor 3 O₆).sum := by
      rw [← sum_phiMap_one_eq_phiMap_sum hc hp2 (by omega)
          (isPartitionOf_partFloor (c := c) (by omega) hlift).1.length_eq
          (.inl (isEnteringPartition_partFloor (c := c) (by omega) hlift)) (by omega),
        partFloor_map_phiOneInv hc hO₆.2.1,
        map_phiMap_one_phiOneInv hc fun g hg ↦ (hfl6_ent g hg).1]
    have hcl_phi : phiMap c p (partCeil c O_lift).sum = (partCeil 3 O₆).sum := by
      rw [← sum_phiMap_one_eq_phiMap_sum hc hp2 (by omega)
          (isPartitionOf_partCeil (c := c) (by omega) hlift).1.length_eq
          (.inr (isExitingPartition_partCeil (c := c) (by omega) hlift)) (by omega),
        partCeil_map_phiOneInv hc hO₆.2.1,
        map_phiMap_one_phiOneInv hc fun g hg ↦ (hcl6_ext g hg).1]
    have hfl6_le := (isPartitionOf_partFloor (c := 3) (by decide) hO₆).2
    have hcl6_ge := (isPartitionOf_partCeil (c := 3) (by decide) hO₆).2
    have hpar : N % 2 = O_lift.sum % 2 := by
      rw [sum_map_phiOneInv_mod_two hc hO₆.2.1, hO₆.sum_eq, phiMap_mod_two hc (by omega) hpN]
    obtain ⟨O', hO', hO'val⟩ :=
      exists_partition_targetOptVal_eq_of_between_floor_ceil (by omega) hlift
        (partFloor_sum_le_of_phiMap_le hc hp2 hp3 hpN hlift (by omega))
        (le_partCeil_sum_of_phiMap_le hc hp2 hp3 hpN hlift (by omega)) hpar
    refine ⟨O', hO', ?_⟩
    rw [optionNimVal_eq_targetOptVal_of_two hp2 hG hO' le_rfl, hO'val,
      targetOptVal_map_phiOneInv hc hO₆.2.1,
      optionNimVal_congr_on fun g hg ↦ cutGrundy_one_six_eq_targetNimSeq (hO₆.one_le hg)]; rfl

/-! ### 2. Case $p = 4$, Case $p \ge 5$, and Joint Strong Induction -/

private def IsReducedFourEntering (c k : ℕ) (E : List ℕ) : Prop :=
  IsPartitionOf E k 4 ∧ IsEnteringPartition c E ∧
    ∃ d h₂ h₃, E.Perm [1, d, h₂, h₃] ∧ h₂ % (2 * c) = 1 ∧ h₃ % (2 * c) = 1

private lemma innumber_mod_one_or_two {c x : ℕ} (hc : 2 ≤ c) (hx : IsInnumber c x) :
    x % (2 * c) = 1 ∨ x % (2 * c) = 2 := by
  obtain ⟨q, s, hs, rfl⟩ := innumber_decomp_two_mul hc hx
  rcases hs with rfl | rfl
  · exact .inl (mul_two_c_add_mod (by omega))
  · exact .inr (mul_two_c_add_mod (by omega))

private lemma reduce_pair_two_four {c d x y : ℕ} (hc : 2 ≤ c) (hd : IsInnumber c d)
    (hx : IsInnumber c x) (hy : IsInnumber c y)
    (hx2 : x % (2 * c) = 2) (hy2 : y % (2 * c) = 2) :
    let n := [1, d, x, y].sum
    ∃ k E, 4 ≤ k ∧ k ≤ n ∧ (n - k) % 2 = 0 ∧ IsReducedFourEntering c k E ∧
      targetOptVal c E = targetOptVal c [1, d, x, y] := by
  intro n
  have hx_eq := (innumber_mod_two_mul_eq_two_spec hx hx2).2
  have hy_eq := (innumber_mod_two_mul_eq_two_spec hy hy2).2
  obtain ⟨hx_in', hx_m', hx_pos'⟩ := isInnumber_sub_one_of_mod_two hc hx hx2
  obtain ⟨hy_in', hy_m', hy_pos'⟩ := isInnumber_sub_one_of_mod_two hc hy hy2
  have hd_pos := hd.1; let E := [1, d, x - 1, y - 1]; let k := E.sum
  have hk_eq : k + 2 = n := by dsimp [k, E, n]; omega
  refine ⟨k, E, by dsimp [k, E]; omega, by omega, by omega,
    ⟨⟨rfl, ?_, rfl⟩, ?_, d, x - 1, y - 1, List.Perm.refl _, hx_m', hy_m'⟩, ?_⟩
  · intro z hz; simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · intro z hz; simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl; exacts [isInnumber_one hc, hd, hx_in', hy_in']
  · simp only [E, targetOptVal_cons, targetOptVal_nil, Nat.xor_zero,
      targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc hx hx2,
      targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc hy hy2]
    congr 1; congr 1
    calc targetNimSeq c (x - 1) ^^^ targetNimSeq c (y - 1)
        = (targetNimSeq c (x - 1) ^^^ targetNimSeq c (y - 1)) ^^^ (5 ^^^ 5) := by simp
      _ = (targetNimSeq c (x - 1) ^^^ 5) ^^^ (targetNimSeq c (y - 1) ^^^ 5) := by ac_rfl

private lemma reduce_entering_four_with_one {c n : ℕ} {O : List ℕ} (hc : 2 ≤ c)
    (hO : IsPartitionOf O n 4) (hent : IsEnteringPartition c O) (h1 : 1 ∈ O) :
    ∃ k E, 4 ≤ k ∧ k ≤ n ∧ (n - k) % 2 = 0 ∧ IsReducedFourEntering c k E ∧
      targetOptVal c E = targetOptVal c O := by
  have hp0 : O.Perm (1 :: O.erase 1) := List.perm_cons_erase h1
  have helen : (O.erase 1).length = 3 := by
    have h := hp0.length_eq; rw [hO.length_eq] at h; simp at h; omega
  obtain ⟨a, b, g, heq⟩ : ∃ a b g, O.erase 1 = [a, b, g] := by
    rcases l : O.erase 1 with _ | ⟨a, _ | ⟨b, _ | ⟨g, _ | _⟩⟩⟩ <;> simp_all
  have hp : O.Perm [1, a, b, g] := heq ▸ hp0
  have ha_in := hent a (hp.symm.subset (by simp))
  have hb_in := hent b (hp.symm.subset (by simp))
  have hg_in := hent g (hp.symm.subset (by simp))
  have hn_ge4 := hO.le_sum; have hzero : (n - n) % 2 = 0 := by omega
  have hp_agb : [1, a, b, g].Perm [1, g, a, b] :=
    List.Perm.cons 1 ((List.Perm.cons a (List.Perm.swap g b [])).trans (List.Perm.swap g a [b]))
  have hp_bag : [1, a, b, g].Perm [1, b, a, g] := List.Perm.cons 1 (List.Perm.swap b a [g])
  have hlift_pair : ∀ d x y, O.Perm [1, d, x, y] → IsInnumber c d → IsInnumber c x →
      IsInnumber c y → x % (2 * c) = 2 → y % (2 * c) = 2 →
      ∃ k E, 4 ≤ k ∧ k ≤ n ∧ (n - k) % 2 = 0 ∧ IsReducedFourEntering c k E ∧
        targetOptVal c E = targetOptVal c O := by
    intro d x y hp' hd hx hy hx2 hy2
    obtain ⟨k, E, hk4, hkn, hpar, hred, hval⟩ := reduce_pair_two_four hc hd hx hy hx2 hy2
    rw [hp'.symm.sum_eq.trans hO.sum_eq] at hkn hpar
    exact ⟨k, E, hk4, hkn, hpar, hred, hval.trans (targetOptVal_perm hp'.symm)⟩
  rcases innumber_mod_one_or_two hc ha_in with ha1 | ha2
  · rcases innumber_mod_one_or_two hc hb_in with hb1 | hb2
    · exact ⟨n, O, hn_ge4, le_rfl, hzero, ⟨hO, hent, g, a, b, hp.trans hp_agb, ha1, hb1⟩, rfl⟩
    · rcases innumber_mod_one_or_two hc hg_in with hg1 | hg2
      · exact ⟨n, O, hn_ge4, le_rfl, hzero, ⟨hO, hent, b, a, g, hp.trans hp_bag, ha1, hg1⟩, rfl⟩
      · exact hlift_pair a b g hp ha_in hb_in hg_in hb2 hg2
  · rcases innumber_mod_one_or_two hc hb_in with hb1 | hb2
    · rcases innumber_mod_one_or_two hc hg_in with hg1 | hg2
      · exact ⟨n, O, hn_ge4, le_rfl, hzero, ⟨hO, hent, a, b, g, hp, hb1, hg1⟩, rfl⟩
      · exact hlift_pair b a g (hp.trans hp_bag) hb_in ha_in hg_in ha2 hg2
    · exact hlift_pair g a b (hp.trans hp_agb) hg_in ha_in hb_in ha2 hb2

private lemma mem_nimSet_four_of_reduced {c k : ℕ} (hc : 2 ≤ c) {E : List ℕ}
    (hred : IsReducedFourEntering c k E) :
    ∀ {d v : ℕ},
      (∀ m, 1 ≤ m → m ≤ (k + d) - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m) →
      targetOptVal c E = (if d % 2 = 0 then v else v ^^^ 1) →
      v ∈ nimSet (k + d) 4 {1, 2 * c}
  | 0, v, hG, hval => by
    rw [Nat.add_zero] at hG ⊢; change targetOptVal c E = v at hval
    exact mem_nimSet_iff.mpr
      ⟨E, hred.1, (optionNimVal_eq_targetOptVal_of_four hG hred.1).trans hval⟩
  | d + 1, v, hG, hval => by
    have ih := mem_nimSet_four_of_reduced hc hred (d := d) (v := v ^^^ 1)
      (fun m hm1 hm2 ↦ hG m hm1 (by omega)) (by
        rw [hval]; rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        · rw [show (d + 1) % 2 = 1 by omega, hd]; simp
        · rw [show (d + 1) % 2 = 0 by omega, hd]; simp)
    simpa [Nat.add_assoc] using mem_nimSet_succ_xor_one_sub_two_le (n := k + d) (p := 4) hc le_rfl
      (fun m hm1 hm2 ↦ hG m hm1 (by omega)) ih

private lemma mem_nimSet_four_iff_reduced {c : ℕ} (hc : 2 ≤ c) :
    ∀ {n v : ℕ}, 4 ≤ n →
      (∀ m, 1 ≤ m → m ≤ n - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m) →
      (v ∈ nimSet n 4 {1, 2 * c} ↔
        ∃ k E, 4 ≤ k ∧ k ≤ n ∧ IsReducedFourEntering c k E ∧
          targetOptVal c E = if (n - k) % 2 = 0 then v else v ^^^ 1)
  | n, v, hn4, hG => by
    constructor
    · intro hmem; obtain ⟨O, hO, rfl⟩ := mem_nimSet_iff.mp hmem
      have hex₁ : ∃ O₁, IsPartitionOf O₁ n 4 ∧
          (¬ IsEnteringPartition c O₁ ∨ (IsEnteringPartition c O₁ ∧ 1 ∈ O₁)) ∧
          optionNimVal {1, 2 * c} O₁ = optionNimVal {1, 2 * c} O := by
        by_cases hent : IsEnteringPartition c O
        · by_cases h1 : 1 ∈ O
          · exact ⟨O, hO, .inr ⟨hent, h1⟩, rfl⟩
          · obtain ⟨O₁, hO₁, _, hch, heq⟩ :=
              exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le hc le_rfl hG hO hent h1
            by_cases hent₁ : IsEnteringPartition c O₁
            · exact ⟨O₁, hO₁, .inr ⟨hent₁, hch.resolve_left (not_not.mpr hent₁)⟩, heq⟩
            · exact ⟨O₁, hO₁, .inl hent₁, heq⟩
        · exact ⟨O, hO, .inl hent, rfl⟩
      obtain ⟨O₁, hO₁, hnot_ent | ⟨hent₁, h1_mem⟩, heq₁⟩ := hex₁
      · have hn5 : 5 ≤ n := by
          by_contra hle4; rcases (by omega : n = 4) with rfl
          exact hnot_ent fun x hx ↦ by
            have := hO₁.one_le hx; have := hO₁.le_of_mem hx
            rw [show x = 1 by omega]; exact isInnumber_one hc
        rw [isEnteringPartition_iff] at hnot_ent; push Not at hnot_ent
        obtain ⟨h, hhO₁, hh_not⟩ := hnot_ent
        obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hhO₁
        obtain ⟨hh2, _, hseq⟩ :=
          not_isOutnumber_sub_one_of_not_isInnumber hc (hO₁.one_le (by simp)) hh_not
        let O₂ := L₁ ++ (h - 1) :: L₂
        have hO₂ : IsPartitionOf O₂ (n - 1) 4 := by
          refine ⟨by
              have hl := hO₁.length_eq
              simp only [O₂, List.length_append, List.length_cons] at hl ⊢; exact hl,
            fun x hx ↦ ?_,
            by have hs := hO₁.sum_eq; simp only [O₂, List.sum_append, List.sum_cons] at hs ⊢; omega⟩
          simp only [O₂, List.mem_append, List.mem_cons] at hx
          rcases hx with hx1 | rfl | hx2
          · exact hO₁.one_le (by simp [hx1])
          · omega
          · exact hO₁.one_le (by simp [hx2])
        have hval₂ : targetOptVal c (L₁ ++ h :: L₂) = targetOptVal c O₂ ^^^ 1 := by
          simp only [O₂, targetOptVal_append, targetOptVal_cons, hseq]; ac_rfl
        have hmem₂ : optionNimVal {1, 2 * c} O ^^^ 1 ∈ nimSet (n - 1) 4 {1, 2 * c} := by
          refine mem_nimSet_iff.mpr ⟨O₂, hO₂, ?_⟩
          rw [optionNimVal_eq_targetOptVal_of_four (fun m hm1 hm2 ↦ hG m hm1 (by omega)) hO₂,
            ← heq₁, optionNimVal_eq_targetOptVal_of_four hG hO₁, hval₂, Nat.xor_xor_cancel_right]
        obtain ⟨k, E, hk4, hkn1, hred, hEval⟩ :=
          (mem_nimSet_four_iff_reduced hc (n := n - 1) (by omega)
            (fun m hm1 hm2 ↦ hG m hm1 (by omega))).mp hmem₂
        refine ⟨k, E, hk4, by omega, hred, ?_⟩
        rw [hEval]; rcases Nat.mod_two_eq_zero_or_one (n - 1 - k) with hpar | hpar
        · rw [show (n - k) % 2 = 1 by omega, hpar]; simp
        · rw [show (n - k) % 2 = 0 by omega, hpar]; simp
      · obtain ⟨k, E, hk4, hkn, hpar0, hred, hEval⟩ :=
          reduce_entering_four_with_one hc hO₁ hent₁ h1_mem
        refine ⟨k, E, hk4, hkn, hred, ?_⟩
        rw [hpar0]; simp only [↓reduceIte]
        rw [hEval, ← optionNimVal_eq_targetOptVal_of_four hG hO₁, heq₁]
    · rintro ⟨k, E, _, hkn, hred, hval⟩
      have hkd : k + (n - k) = n := Nat.add_sub_of_le hkn
      rw [← hkd]; exact mem_nimSet_four_of_reduced hc hred (by rwa [hkd]) hval
termination_by n _ _ _ => n

private lemma reduced_sum_decomp {c k : ℕ} {E : List ℕ} (hc : 2 ≤ c)
    (hred : IsReducedFourEntering c k E) :
    ∃ Q S, (S = 4 ∨ S = 5) ∧ k = 2 * c * Q + S := by
  obtain ⟨hE, hent, d, h₂, h₃, hperm, hm₂, hm₃⟩ := hred
  obtain ⟨q₁, r₁, hr₁, hd_eq⟩ := innumber_decomp_two_mul hc (hent d (hperm.symm.subset (by simp)))
  obtain ⟨q₂, r₂, hr₂, hh₂_eq⟩ :=
    innumber_decomp_two_mul hc (hent h₂ (hperm.symm.subset (by simp)))
  obtain ⟨q₃, r₃, hr₃, hh₃_eq⟩ :=
    innumber_decomp_two_mul hc (hent h₃ (hperm.symm.subset (by simp)))
  have hr₂1 : r₂ = 1 := by rw [hh₂_eq, mul_two_c_add_mod (by omega)] at hm₂; exact hm₂
  have hr₃1 : r₃ = 1 := by rw [hh₃_eq, mul_two_c_add_mod (by omega)] at hm₃; exact hm₃
  refine ⟨q₁ + q₂ + q₃, 3 + r₁, by omega, ?_⟩
  rw [hE.sum_eq.symm.trans hperm.sum_eq]; simp only [List.sum_cons, List.sum_nil]
  rw [hd_eq, hh₂_eq, hh₃_eq, hr₂1, hr₃1]; ring

private lemma four_five_le_iff_phiMap_four_le {c Q S N : ℕ} (hc : 3 ≤ c)
    (hS : S = 4 ∨ S = 5) (hN : 4 ≤ N) :
    2 * c * Q + S ≤ N ↔ phiMap c 4 (2 * c * Q + S) ≤ phiMap c 4 N := by
  obtain ⟨kN, bN, sN, _, hs1, hs2, hN_eq⟩ := twelve_block_split c (by omega) (by omega : 1 ≤ N)
  let qN := 6 * kN + bN
  have hN_q : N = 2 * c * qN + sN := by rw [hN_eq]; dsimp [qN]; ring
  rw [phiMap_four_mul_add_of_le_six hc (by omega) (by omega) (by omega), hN_q,
    phiMap_four_mul_add_eq hc hs1 hs2 (by omega)]
  constructor
  · intro hle
    have hQq : Q ≤ qN := by
      by_contra hgt
      have := Nat.mul_le_mul_left (2 * c) (by omega : qN + 1 ≤ Q)
      have : 1 ≤ S := by omega
      nlinarith
    rcases eq_or_lt_of_le hQq with rfl | hlt <;> split_ifs <;> omega
  · intro hphi
    rcases eq_or_lt_of_le (by split_ifs at hphi <;> omega : Q ≤ qN) with rfl | hlt
    · split_ifs at hphi <;> omega
    · have := Nat.mul_le_mul_left (2 * c) hlt
      have : S ≤ 5 := by omega
      nlinarith

private lemma nimSet_case_four_le {c N : ℕ} (hc : 3 ≤ c) (hN : 4 ≤ N)
    (hG : ∀ m, 1 ≤ m → m ≤ N - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m) :
    nimSet N 4 {1, 2 * c} = nimSet (phiMap c 4 N) 4 {1, 6} := by
  have hphi4_ge : 4 ≤ phiMap c 4 N := phiMap_ge_part c (by decide) N
  have hnot_all2_of_one : ∀ L : List ℕ, 1 ∈ L → ¬ (4 = 4 ∧ ∀ h ∈ L, h % (2 * c) = 2) := by
    rintro L h1 ⟨_, hall⟩; have hm := hall 1 h1; rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
  ext v
  rw [mem_nimSet_four_iff_reduced (by omega) hN (fun m hm1 hm2 ↦ hG m hm1 (by omega)),
    show ({1, 6} : Set ℕ) = {1, 2 * 3} from rfl,
    mem_nimSet_four_iff_reduced (c := 3) (by decide) hphi4_ge
      (fun _ hm1 _ ↦ cutGrundy_one_six_eq_targetNimSeq hm1)]
  constructor
  · rintro ⟨k, E, hk4, hkN, hred, hEval⟩
    obtain ⟨Q, S, hS, hk_eq⟩ := reduced_sum_decomp (by omega) hred
    obtain ⟨hE, hent, d, h₂, h₃, hperm, hm₂, hm₃⟩ := hred
    let E₆ := E.map (phiMap c 1)
    have hE6_pos : ∀ y ∈ E₆, 1 ≤ y := List.forall_mem_map.mpr fun h _ ↦ phiMap_ge_part c le_rfl h
    have hE6_ent : IsEnteringPartition 3 E₆ :=
      List.forall_mem_map.mpr fun h hh ↦
        (isInnumber_three_phiMap_one_iff hc (hE.one_le hh)).mpr (hent h hh)
    have hE6_sum : E₆.sum = phiMap c 4 k := by
      rw [← hE.sum_eq]
      exact sum_phiMap_one_eq_phiMap_sum hc (by decide) le_rfl hE.length_eq (.inl hent)
        (hnot_all2_of_one E (hperm.symm.subset (by simp)))
    have hperm6 : E₆.Perm [1, phiMap c 1 d, phiMap c 1 h₂, phiMap c 1 h₃] := by
      simpa [E₆, phiMap_one_eq_one_of_eq_one] using hperm.map (phiMap c 1)
    have hm₂6 : phiMap c 1 h₂ % 6 = 1 :=
      ((phiMap_one_innumber_mod_six hc (hent h₂ (hperm.symm.subset (by simp)))).1).trans hm₂
    have hm₃6 : phiMap c 1 h₃ % 6 = 1 :=
      ((phiMap_one_innumber_mod_six hc (hent h₃ (hperm.symm.subset (by simp)))).1).trans hm₃
    have hk6_le : phiMap c 4 k ≤ phiMap c 4 N := by
      rw [hk_eq] at hkN ⊢; exact (four_five_le_iff_phiMap_four_le hc hS hN).mp hkN
    refine ⟨phiMap c 4 k, E₆, phiMap_ge_part c (by decide) k, hk6_le,
      ⟨⟨by simp [E₆, hE.length_eq], hE6_pos, hE6_sum⟩, hE6_ent,
        phiMap c 1 d, phiMap c 1 h₂, phiMap c 1 h₃, hperm6, hm₂6, hm₃6⟩, ?_⟩
    rw [targetOptVal_three_map_phiMap_one hc hE.2.1, hEval]
    have := phiMap_mod_two hc (by decide) hN; have := phiMap_mod_two hc (by decide) hk4
    rw [show (phiMap c 4 N - phiMap c 4 k) % 2 = (N - k) % 2 by omega]
  · rintro ⟨k₆, E₆, _, hk6_le, hred6, hEval6⟩
    obtain ⟨hE6, hent6, d₆, g₂, g₃, hperm6, hm₂6, hm₃6⟩ := hred6
    let E := E₆.map (phiOneInv c)
    have hE_pos := List.forall_mem_map.mpr fun g hg ↦ (phiOneInv_spec hc (hE6.one_le hg)).1
    have hE_ent : IsEnteringPartition c E :=
      List.forall_mem_map.mpr fun g hg ↦ by
        have hsp := phiOneInv_spec hc (hE6.one_le hg)
        exact (isInnumber_three_phiMap_one_iff hc hsp.1).mp (hsp.2.1.symm ▸ hent6 g hg)
    have hinv1 : phiOneInv c 1 = 1 := by
      rw [show (1 : ℕ) = 0 * 36 + (6 * 0 + 1) by decide,
        phiOneInv_twelve_block le_rfl (by decide), show remInv c 1 = 1 from rfl]; omega
    have hperm : E.Perm [1, phiOneInv c d₆, phiOneInv c g₂, phiOneInv c g₃] := by
      simpa [E, hinv1] using hperm6.map (phiOneInv c)
    have hm₂ : phiOneInv c g₂ % (2 * c) = 1 :=
      ((phiOneInv_innumber_three_mod hc (hent6 g₂ (hperm6.symm.subset (by simp)))).1).trans hm₂6
    have hm₃ : phiOneInv c g₃ % (2 * c) = 1 :=
      ((phiOneInv_innumber_three_mod hc (hent6 g₃ (hperm6.symm.subset (by simp)))).1).trans hm₃6
    have hE_red : IsReducedFourEntering c E.sum E :=
      ⟨⟨by simp [E, hE6.length_eq], hE_pos, rfl⟩, hE_ent,
        phiOneInv c d₆, phiOneInv c g₂, phiOneInv c g₃, hperm, hm₂, hm₃⟩
    have hE_ge4 : 4 ≤ E.sum := hE_red.1.le_sum
    have hphi_sum : phiMap c 4 E.sum = k₆ := by
      rw [← sum_phiMap_one_eq_phiMap_sum hc (by decide) le_rfl hE_red.1.length_eq (.inl hE_ent)
        (hnot_all2_of_one E (hperm.symm.subset (by simp))),
        map_phiMap_one_phiOneInv hc hE6.2.1, hE6.sum_eq]
    obtain ⟨Q, S, hS, hE_eq⟩ := reduced_sum_decomp (by omega) hE_red
    have hk_le : E.sum ≤ N := by
      rw [hE_eq]
      exact (four_five_le_iff_phiMap_four_le hc hS hN).mpr
        (by rw [← hE_eq, hphi_sum]; exact hk6_le)
    refine ⟨E.sum, E, hE_ge4, hk_le, hE_red, ?_⟩
    rw [targetOptVal_map_phiOneInv hc hE6.2.1, hEval6]
    have := phiMap_mod_two hc (by decide) hN; have := phiMap_mod_two hc (by decide) hE_ge4
    rw [← hphi_sum, show (phiMap c 4 N - phiMap c 4 E.sum) % 2 = (N - E.sum) % 2 by omega]

private lemma phiMap_succ_succ {c p n : ℕ} (hp : 1 ≤ p) :
    phiMap c (p + 1) (n + 1) = phiMap c p n + 1 := by
  rw [phiMap_def, phiMap_def, Nat.add_sub_add_right]
  have := (remMap_bounds c ((n - p) % (2 * c) + 1)).1; omega

private lemma nimSet_add_add_eq_le {c n p : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p) :
    ∀ {k : ℕ}, (∀ m, 1 ≤ m → m ≤ (n + k) - 4 → cutGrundy {1, 2 * c} m = targetNimSeq c m) →
      nimSet (n + k) (p + k) {1, 2 * c} = nimSet n p {1, 2 * c}
  | 0, _ => rfl
  | k + 1, hG => by
    rw [show n + (k + 1) = (n + k) + 1 by omega, show p + (k + 1) = (p + k) + 1 by omega,
      nimSet_succ_succ_eq_sub_three_le hc (by omega) (fun m hm1 hm2 ↦ hG m hm1 (by omega)),
      nimSet_add_add_eq_le hc hp (fun m hm1 hm2 ↦ hG m hm1 (by omega))]

private lemma nimSet_two_mul_add_one_step {c N : ℕ} (hc : 3 ≤ c) (hN : 1 ≤ N)
    (hG : ∀ m, 1 ≤ m → m ≤ N - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hA : ∀ n', n' ≤ N → 7 ≤ n' →
      nimSet n' 7 {1, 2 * c} = nimSet (phiMap c 7 n') 7 {1, 6}) :
    nimSet N (2 * c + 1) {1, 2 * c} = nimSet (phiMap c 1 N) 7 {1, 6} := by
  by_cases hlt : N < 2 * c + 1
  · rw [nimSet_eq_empty_of_lt _ hlt, nimSet_eq_empty_of_lt _ (phiMap_one_lt_seven_of_lt hc hN hlt)]
  · have hge : 2 * c + 1 ≤ N := Nat.le_of_not_lt hlt
    let n₀ := N - (2 * c - 6)
    have hn0_add : n₀ + (2 * c - 6) = N := by dsimp [n₀]; omega
    rw [← hn0_add, show 2 * c + 1 = 7 + (2 * c - 6) by omega,
      nimSet_add_add_eq_le (by omega) (by decide) (fun m hm1 hm2 ↦ hG m hm1 (by omega)),
      hA n₀ (by dsimp [n₀]; omega) (by dsimp [n₀]; omega)]
    congr 1
    let q := (N - (2 * c + 1)) / (2 * c); let r := (N - (2 * c + 1)) % (2 * c) + 1
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ 2 * c := by
      dsimp [r]; have := Nat.mod_lt (N - (2 * c + 1)) (by omega : 0 < 2 * c); omega
    have hdiv := Nat.div_add_mod (N - (2 * c + 1)) (2 * c)
    change 2 * c * q + (r - 1) = N - (2 * c + 1) at hdiv
    have hmul_q : 2 * c * (q + 1) = 2 * c * q + 2 * c := by ring
    rw [hn0_add, show n₀ = 2 * c * q + r + 7 - 1 by dsimp [n₀]; omega,
      phiMap_mul_add (by decide) hr1 hr2]
    conv_rhs => rw [show N = 2 * c * (q + 1) + r + 1 - 1 by omega, phiMap_mul_add le_rfl hr1 hr2]
    omega

private lemma phiMap_two_decomp {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    ∃ q r, 1 ≤ r ∧ r ≤ 2 * c ∧ n = 2 * c * q + r + 1 ∧ phiMap c 2 n = 6 * q + remMap c r + 1 := by
  let q := (n - 2) / (2 * c); let r := (n - 2) % (2 * c) + 1
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 2 * c := by dsimp [r]; have := Nat.mod_lt (n - 2) (by omega : 0 < 2 * c); omega
  have hn_eq : n = 2 * c * q + r + 1 := by
    dsimp [q, r]; have := Nat.div_add_mod (n - 2) (2 * c); omega
  refine ⟨q, r, hr1, hr2, hn_eq, ?_⟩
  rw [show n = 2 * c * q + r + 2 - 1 by omega, phiMap_mul_add (by decide) hr1 hr2]; omega

private lemma joint_induction {c : ℕ} (hc : 3 ≤ c) :
    ∀ N : ℕ,
      (∀ p, 2 ≤ p → p ≤ N → nimSet N p {1, 2 * c} = nimSet (phiMap c p N) p {1, 6}) ∧
        cutGrundy {1, 2 * c} N = cutGrundy {1, 6} (phiMap c 1 N) := by
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    have hG : ∀ m, 1 ≤ m → m ≤ N - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m := by
      intro m hm1 hm2
      rw [(ih m (by omega)).2, cutGrundy_one_six_eq_targetNimSeq (phiMap_ge_part c le_rfl m),
        targetNimSeq_three_phiMap_one hc hm1]
    have hpartA : ∀ p, 2 ≤ p → p ≤ N →
        nimSet N p {1, 2 * c} = nimSet (phiMap c p N) p {1, 6} := fun p hp2 hpN ↦ by
      rcases (by omega : p ≤ 3 ∨ p = 4 ∨ 5 ≤ p) with hp3 | rfl | hp5
      · exact nimSet_case_two_three_le hc hp2 hp3 hpN hG
      · exact nimSet_case_four_le hc hpN hG
      · rw [show N = (N - 1) + 1 by omega, show p = (p - 1) + 1 by omega,
          nimSet_succ_succ_eq_sub_three_le (by omega) (by omega)
            (fun m hm1 hm2 ↦ hG m hm1 (by omega)),
          (ih (N - 1) (by omega)).1 (p - 1) (by omega) (by omega), phiMap_succ_succ (by omega),
          ← nimSet_succ_succ_eq_le (c := 3) (by decide) (by omega)
            (fun _ hm1 _ ↦ cutGrundy_one_six_eq_targetNimSeq hm1)]
    refine ⟨hpartA, ?_⟩
    rcases (by omega : N = 0 ∨ N = 1 ∨ 2 ≤ N) with rfl | rfl | hN2
    · have hphi0 : phiMap c 1 0 = 1 := by rw [phiMap_def]; simp [remMap_one]
      rw [hphi0, cutGrundy_zero, cutGrundy_one]
    · rw [phiMap_one_eq_one_of_eq_one, cutGrundy_one, cutGrundy_one]
    · have h2a := nimSet_two_mul_add_one_step hc (by omega) hG fun n' hn' hp7 ↦ by
        rcases eq_or_lt_of_le hn' with rfl | hlt
        · exact hpartA 7 (by decide) hp7
        · exact (ih n' hlt).1 7 (by decide) hp7
      have hunion : nimSet N 2 {1, 2 * c} ∪ nimSet N (2 * c + 1) {1, 2 * c} =
          nimSet (phiMap c 1 N) 2 {1, 6} ∪ nimSet (phiMap c 1 N) 7 {1, 6} := by
        obtain ⟨q, r, hr1, hr2, hN_eq, hphi2⟩ := phiMap_two_decomp (c := c) (n := N) (by omega) hN2
        rw [hpartA 2 le_rfl hN2, h2a, hphi2]
        have hcmp := phiMap_two_vs_phiMap_one (q := q) hc hr1 hr2
        by_cases hcond : 5 ≤ r + 1 ∧ r + 1 ≤ 2 * c - 3 ∧ (r + 1) % 2 = 1
        · obtain ⟨h1_eq, h2_eq⟩ := hcmp.1 hcond
          rw [← hN_eq] at h1_eq; rw [h2_eq, h1_eq, nimSet_one_six_union_six_mul_add_five_eq q]
        · have heq := hcmp.2 hcond; rw [← hN_eq] at heq; rw [heq]
      rw [cutGrundy_pair_eq_mex le_rfl (by omega) N,
        cutGrundy_pair_eq_mex le_rfl (by decide) (phiMap c 1 N)]
      exact Nat.mex_congr hunion

/-- Single-pile Grundy reduction from `{1, 2 * c}` (`3 ≤ c`) to `{1, 6}` via `phiMap c 1`. -/
theorem cutGrundy_eq_cutGrundy_one_six_phiMap_one {c : ℕ} (hc : 3 ≤ c) (n : ℕ) :
    cutGrundy {1, 2 * c} n = cutGrundy {1, 6} (phiMap c 1 n) := (joint_induction hc n).2

/-- General `phiMap c p` nim-set correspondence between `{1, 2 * c}` (`3 ≤ c`) and `{1, 6}` for all
`2 ≤ p ≤ n`. -/
theorem nimSet_phiMap_eq {c n p : ℕ} (hc : 3 ≤ c) (hp : 2 ≤ p) (hpn : p ≤ n) :
    nimSet n p {1, 2 * c} = nimSet (phiMap c p n) p {1, 6} := (joint_induction hc n).1 p hp hpn

/-- Shifted-index form of the `phiMap c p` nim-set correspondence for `3 ≤ c`, `1 ≤ k`, and
`2 ≤ p`. -/
theorem nimSet_add_sub_one_eq_phiMap {c k p : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    nimSet (k + p - 1) p {1, 2 * c} = nimSet (phiMap c p (k + p - 1)) p {1, 6} :=
  nimSet_phiMap_eq hc hp (by omega)

/-! ### 3. Main Target Sequence, Arithmetic-Periodicity, and Intermediate Nim-Set Claims -/

/-- For every `c ≥ 2` and pile size `n ≥ 1`, the single-pile nim-sequence `cutGrundy {1, 2 * c} n`
equals the explicit arithmetic-periodic sequence `targetNimSeq c n`. -/
theorem cutGrundy_one_two_mul_eq_targetNimSeq {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    cutGrundy {1, 2 * c} n = targetNimSeq c n := by
  rcases eq_or_lt_of_le hc with rfl | hc3
  · rw [show 2 * 2 = 4 from rfl]; exact cutGrundy_one_four_eq_targetNimSeq hn
  · rw [cutGrundy_eq_cutGrundy_one_six_phiMap_one hc3 n,
      cutGrundy_one_six_eq_targetNimSeq (phiMap_ge_part c le_rfl n),
      targetNimSeq_three_phiMap_one hc3 hn]

/-- For every `c ≥ 2`, `cutGrundy {1, 2 * c}` is arithmetic-periodic on positive inputs with period
`12 * c` and saltus `8`. -/
theorem isArithPeriodicWith_cutGrundy_one_two_mul {c : ℕ} (hc : 2 ≤ c) :
    IsArithPeriodicWith (cutGrundy {1, 2 * c}) (12 * c) 8 := by
  refine isArithPeriodicWith_iff.mpr ⟨by omega, by decide, fun n hn ↦ ?_⟩
  rw [cutGrundy_one_two_mul_eq_targetNimSeq hc (by omega),
    cutGrundy_one_two_mul_eq_targetNimSeq hc hn, targetNimSeq_add_twelve_mul (by omega) hn]

/-- For every `c ≥ 2`, `cutGrundy {1, 2 * c}` is arithmetic-periodic on positive inputs. -/
theorem isArithPeriodic_cutGrundy_one_two_mul {c : ℕ} (hc : 2 ≤ c) :
    IsArithPeriodic (cutGrundy {1, 2 * c}) :=
  isArithPeriodic_iff_exists_isArithPeriodicWith.mpr
    ⟨12 * c, 8, isArithPeriodicWith_cutGrundy_one_two_mul hc⟩

/-- Adjacent `2`-part nim-sets differ by bitwise XOR with `1` whenever `(n - 1) % (2 * c) + 1 ≥ 5`
(`2 ≤ c`, `2 ≤ n`). -/
theorem nimSet_two_eq_image_xor_one {c n : ℕ} (hc : 2 ≤ c) (hn : 2 ≤ n)
    (hrem : 5 ≤ (n - 1) % (2 * c) + 1) :
    nimSet n 2 {1, 2 * c} = (· ^^^ 1) '' nimSet (n - 1) 2 {1, 2 * c} := by
  have hG := fun {m} (hm1 : 1 ≤ m) ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm1
  ext v; simp only [Set.mem_image, mem_nimSet_iff]; constructor
  · rintro ⟨O, hO, rfl⟩
    have hnot_ent : ¬ IsEnteringPartition c O := by
      intro hent
      obtain ⟨Q, R, hsum, hR_lo, hR_hi, _⟩ := entering_list_sum_decomp hc hent
      rw [hO.sum_eq] at hsum; rw [hO.length_eq] at hR_lo hR_hi
      have hm : (n - 1) % (2 * c) = R - 1 := by
        rw [show n - 1 = 2 * c * Q + (R - 1) by omega, mul_two_c_add_mod (by omega)]
      omega
    have hO_succ : IsPartitionOf O ((n - 1) + 1) 2 := by rwa [Nat.sub_add_cancel (by omega)]
    obtain ⟨O', hO', heq⟩ :=
      exists_partition_nimVal_xor_one_of_not_entering_le hc le_rfl
        (fun _ hm1 _ ↦ hG hm1) hO_succ hnot_ent
    exact ⟨optionNimVal {1, 2 * c} O', ⟨O', hO', rfl⟩, heq.symm⟩
  · rintro ⟨w, ⟨O', hO', rfl⟩, rfl⟩
    have hnot_ext : ¬ IsExitingPartition c O' := by
      intro hext
      obtain ⟨Q, T, hsum, hT, _⟩ := exiting_list_sum_decomp hc hext
      rw [hO'.sum_eq] at hsum; rw [hO'.length_eq] at hT
      have hm : (n - 1) % (2 * c) = T := by rw [hsum, mul_two_c_add_mod (by omega)]
      omega
    obtain ⟨O, hO, heq⟩ :=
      exists_partition_nimVal_xor_one_of_not_exiting_le hc le_rfl
        (fun _ hm1 _ ↦ hG hm1) hO' hnot_ext
    rw [Nat.sub_add_cancel (by omega)] at hO; exact ⟨O, hO, heq⟩

/-- Adjacent `3`-part nim-sets differ by bitwise XOR with `1` whenever `(n - 1) % (2 * c) + 1 ≥ 6`
(`2 ≤ c`, `3 ≤ n`). -/
theorem nimSet_three_eq_image_xor_one {c n : ℕ} (hc : 2 ≤ c) (hn : 3 ≤ n)
    (hrem : 6 ≤ (n - 1) % (2 * c) + 1) :
    nimSet n 3 {1, 2 * c} = (· ^^^ 1) '' nimSet (n - 1) 3 {1, 2 * c} := by
  have hc3 : 3 ≤ c := by have := Nat.mod_lt (n - 1) (by omega : 0 < 2 * c); omega
  have hG := fun {m} (hm1 : 1 ≤ m) ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm1
  ext v; simp only [Set.mem_image, mem_nimSet_iff]; constructor
  · rintro ⟨O, hO, rfl⟩
    by_cases hent : IsEnteringPartition c O
    · obtain ⟨Q, R, hsum, hR_lo, hR_hi, hall⟩ := entering_list_sum_decomp hc hent
      rw [hO.sum_eq] at hsum; rw [hO.length_eq] at hR_lo hR_hi hall
      have hall2 := hall (by
        have hm : (n - 1) % (2 * c) = R - 1 := by
          rw [show n - 1 = 2 * c * Q + (R - 1) by omega, mul_two_c_add_mod (by omega)]
        omega)
      have hlen := hO.length_eq
      obtain ⟨a, b, d, rfl⟩ : ∃ a b d, O = [a, b, d] := by
        rcases O with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩ <;> simp at hlen; exact ⟨a, b, d, rfl⟩
      have ha_in := hent a (by simp); have hb_in := hent b (by simp); have hd_in := hent d (by simp)
      have ha_sp := (innumber_mod_two_mul_eq_two_spec ha_in (hall2 a (by simp))).2
      have hb_sp := (innumber_mod_two_mul_eq_two_spec hb_in (hall2 b (by simp))).2
      have hd_sp := (innumber_mod_two_mul_eq_two_spec hd_in (hall2 d (by simp))).2
      have hsum_abd := hO.sum_eq; simp only [List.sum_cons, List.sum_nil] at hsum_abd
      let O' := [a + 1, b - 1, d - 1]
      have hO' : IsPartitionOf O' (n - 1) 3 := by
        refine ⟨rfl, fun x hx ↦ ?_, by simp only [O', List.sum_cons, List.sum_nil]; omega⟩
        simp only [O', List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      refine ⟨optionNimVal {1, 2 * c} O', ⟨O', hO', rfl⟩, ?_⟩
      rw [optionNimVal_congr_on fun x hx ↦ hG (hO'.one_le hx),
        optionNimVal_congr_on fun x hx ↦ hG (hO.one_le hx),
        show (O'.map (targetNimSeq c)).foldr (· ^^^ ·) 0 = targetOptVal c O' from rfl,
        show ([a, b, d].map (targetNimSeq c)).foldr (· ^^^ ·) 0 = targetOptVal c [a, b, d] from rfl,
        targetOptVal_triple_add_sub_sub hc ha_in hb_in hd_in
          (hall2 a (by simp)) (hall2 b (by simp)) (hall2 d (by simp)),
        Nat.xor_xor_cancel_right]
    · have hO_succ : IsPartitionOf O ((n - 1) + 1) 3 := by rwa [Nat.sub_add_cancel (by omega)]
      obtain ⟨O', hO', heq⟩ :=
        exists_partition_nimVal_xor_one_of_not_entering_le hc (by decide)
          (fun _ hm1 _ ↦ hG hm1) hO_succ hent
      exact ⟨optionNimVal {1, 2 * c} O', ⟨O', hO', rfl⟩, heq.symm⟩
  · rintro ⟨w, ⟨O', hO', rfl⟩, rfl⟩
    have hnot_ext : ¬ IsExitingPartition c O' := by
      intro hext
      obtain ⟨Q, T, hsum, hT, _⟩ := exiting_list_sum_decomp hc hext
      rw [hO'.sum_eq] at hsum; rw [hO'.length_eq] at hT
      have hm : (n - 1) % (2 * c) = T := by rw [hsum, mul_two_c_add_mod (by omega)]
      omega
    obtain ⟨O, hO, heq⟩ :=
      exists_partition_nimVal_xor_one_of_not_exiting_le hc (by decide)
        (fun _ hm1 _ ↦ hG hm1) hO' hnot_ext
    rw [Nat.sub_add_cancel (by omega)] at hO; exact ⟨O, hO, heq⟩

/-- Reduction of the `(2 * c + 1)`-part nim-set under `{1, 2 * c}` (`3 ≤ c`, `1 ≤ n`) to the
`7`-part nim-set at `phiMap c 1 n` under `{1, 6}`. -/
theorem nimSet_two_mul_add_one_eq_nimSet_seven {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    nimSet n (2 * c + 1) {1, 2 * c} = nimSet (phiMap c 1 n) 7 {1, 6} :=
  nimSet_two_mul_add_one_step hc hn
    (fun _ hm1 _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq (by omega) hm1)
    (fun _ _ hp7 ↦ nimSet_phiMap_eq hc (by decide) hp7)

/-- First-period relationship (`1 ≤ n ≤ 12 * c`, `3 ≤ c`) between `nimSet n 2 {1, 2 * c}` and
`nimSet (phiMap c 1 n) 2 {1, 6}`: they agree except at `n = 8 * c + a` with odd
`a ∈ [5, 2 * c - 3]`, where `1` is adjoined. -/
theorem nimSet_two_firstPeriod_eq_phiMap_one {c n : ℕ} (hc : 3 ≤ c) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 12 * c) :
    nimSet n 2 {1, 2 * c} =
      if ∃ a ≤ 2 * c - 3, 5 ≤ a ∧ a % 2 = 1 ∧ n = 8 * c + a then
        nimSet (phiMap c 1 n) 2 {1, 6} ∪ {1}
      else nimSet (phiMap c 1 n) 2 {1, 6} := by
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have hfalse : ¬ ∃ a ≤ 2 * c - 3, 5 ≤ a ∧ a % 2 = 1 ∧ 1 = 8 * c + a := by
      rintro ⟨a, _, _, _, h⟩; omega
    simp only [hfalse, ↓reduceIte, phiMap_one_eq_one_of_eq_one,
      nimSet_eq_empty_of_lt _ (by decide : 1 < 2)]
  · obtain ⟨q, r, hr1, hr2, hn_eq, hphi2⟩ :=
      phiMap_two_decomp (c := c) (n := n) (by omega) (by omega)
    rw [nimSet_phiMap_eq hc le_rfl (by omega), hphi2]
    have hcmp := phiMap_two_vs_phiMap_one (q := q) hc hr1 hr2
    by_cases hcond : 5 ≤ r + 1 ∧ r + 1 ≤ 2 * c - 3 ∧ (r + 1) % 2 = 1
    · obtain ⟨h1_eq, h2_eq⟩ := hcmp.1 hcond
      rw [← hn_eq] at h1_eq
      rw [h2_eq, h1_eq, nimSet_one_six_two_six_mul_add_five_eq (by nlinarith)]
      have hiff : (∃ a ≤ 2 * c - 3, 5 ≤ a ∧ a % 2 = 1 ∧ n = 8 * c + a) ↔ q = 4 := by
        refine ⟨fun ⟨a, ha2, ha1, _, han⟩ ↦ ?_,
          fun hq4 ↦ ⟨r + 1, hcond.2.1, hcond.1, hcond.2.2, by rw [hq4] at hn_eq; omega⟩⟩
        have ha_hi : a + 3 ≤ 2 * c := by omega
        have hr_hi : r + 4 ≤ 2 * c := by omega
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_left (2 * c) hlt; nlinarith
        · have := Nat.mul_le_mul_left (2 * c) hgt; nlinarith
      simp only [hiff]
    · have heq := hcmp.2 hcond; rw [← hn_eq] at heq
      have hfalse : ¬ ∃ a ≤ 2 * c - 3, 5 ≤ a ∧ a % 2 = 1 ∧ n = 8 * c + a := by
        rintro ⟨a, ha2, ha1, ha_odd, han⟩
        have hra_mod : (2 * c * q + r + 1) % (2 * c) = a := by
          rw [← hn_eq, han, show 8 * c + a = 2 * c * 4 + a by ring, mul_two_c_add_mod (by omega)]
        have hr_lt : r + 1 < 2 * c := by
          rcases (by omega : r + 1 < 2 * c ∨ r + 1 = 2 * c ∨ r + 1 = 2 * c + 1) with
            hlt | heq_2c | heq_2c1
          · exact hlt
          · rw [show 2 * c * q + r + 1 = 2 * c * q + (r + 1) by omega, heq_2c,
              show 2 * c * q + 2 * c = (q + 1) * (2 * c) by ring, Nat.mul_mod_left] at hra_mod
            omega
          · rw [show 2 * c * q + r + 1 = 2 * c * q + (r + 1) by omega, heq_2c1,
              show 2 * c * q + (2 * c + 1) = 2 * c * (q + 1) + 1 by ring,
              mul_two_c_add_mod (by omega)] at hra_mod
            omega
        rw [show 2 * c * q + r + 1 = 2 * c * q + (r + 1) by omega,
          mul_two_c_add_mod hr_lt] at hra_mod
        exact hcond ⟨by omega, by omega, by omega⟩
      simp only [hfalse, ↓reduceIte, heq]

end Papers.arxiv_2203_02457
