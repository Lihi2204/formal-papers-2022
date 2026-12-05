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

public import Papers.arxiv_2203_02457.Defs

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Lattice.Nat

/-!
# Known Nim-Sequence Formulas for Special Cut-Sets

This module proves the closed-form nim-sequences and arithmetic-periodicity properties for the four
families of normal-play $\mathrm{CUT}$ games summarized in Section 2, Table 1, under standard Lean
axioms.

## Main declarations

- `cutGrundy_of_one_notMem`, `isArithPeriodicWith_cutGrundy_of_one_notMem`
- `cutGrundy_of_one_mem_forall_odd`
- `cutGrundy_of_one_two_three_subset`, `isArithPeriodicWith_cutGrundy_of_one_two_three_subset`
- `cutGrundy_one_three_two_mul`, `isArithPeriodicWith_cutGrundy_one_three_two_mul`

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 2, Table 1:
    - Row 1 ($1 \notin \mathcal{C}$, sequence $(0)^c(+1)$): `cutGrundy_of_one_notMem`,
      `isArithPeriodicWith_cutGrundy_of_one_notMem`.
    - Row 2 ($1 \in \mathcal{C}$ and all elements of $\mathcal{C}$ odd, sequence $(0, 1)$):
      `cutGrundy_of_one_mem_forall_odd`.
    - Row 3 ($\{1, 2, 3\} \subseteq \mathcal{C}$, sequence $(0)(+1)$):
      `cutGrundy_of_one_two_three_subset`,
      `isArithPeriodicWith_cutGrundy_of_one_two_three_subset`.
    - Row 4 ($\mathcal{C} = \{1, 3, 2c\}$, sequence $(0, 1)^c(+2)$):
      `cutGrundy_one_three_two_mul`, `isArithPeriodicWith_cutGrundy_one_three_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Known Cut-Set Formulas -/

private lemma xor_le_add_nat : ∀ a b : ℕ, a ^^^ b ≤ a + b := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have ih' := ih (a / 2) (Nat.div_lt_self ha (by decide)) (b / 2)
      have ha2 := Nat.div_add_mod a 2
      have hb2 := Nat.div_add_mod b 2
      have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have h0 : (a ^^^ b).testBit 0 = (a.testBit 0 != b.testBit 0) := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at h0
        have ha1 := Nat.mod_lt a (by decide : 0 < 2)
        have hb1 := Nat.mod_lt b (by decide : 0 < 2)
        have hab1 := Nat.mod_lt (a ^^^ b) (by decide : 0 < 2)
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb0 <;>
          rcases (by omega : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1) with hab0 | hab0 <;>
          simp_all
      have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) :=
        Nat.eq_of_testBit_eq fun i ↦ by
          simp only [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.testBit_xor]
      have hdiv_add := Nat.div_add_mod (a ^^^ b) 2
      have h1 : a % 2 < 2 := Nat.mod_lt a (by decide)
      have h2 : b % 2 < 2 := Nat.mod_lt b (by decide)
      have h3 : (a % 2) ^^^ (b % 2) ≤ a % 2 + b % 2 := by
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb0 <;>
          simp [ha0, hb0]
      omega

private lemma foldr_xor_le_sum : ∀ L : List ℕ, L.foldr (· ^^^ ·) 0 ≤ L.sum
  | [] => le_rfl
  | a :: L =>
    le_trans (xor_le_add_nat a (L.foldr (· ^^^ ·) 0))
      (Nat.add_le_add_left (foldr_xor_le_sum L) a)

private lemma sum_map_div_le_div_sum {c : ℕ} (hc : 0 < c) :
    ∀ L : List ℕ, (L.map fun h ↦ (h - 1) / c).sum ≤ (L.map fun h ↦ h - 1).sum / c
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.sum_cons]
    have ih := sum_map_div_le_div_sum hc L
    have hmul : c * ((a - 1) / c + (L.map fun h ↦ h - 1).sum / c) ≤
        (a - 1) + (L.map fun h ↦ h - 1).sum := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_div_le (a - 1) c) (Nat.mul_div_le _ c)
    exact le_trans (Nat.add_le_add_left ih _)
      ((Nat.le_div_iff_mul_le hc).mpr (by simpa [Nat.mul_comm] using hmul))

private lemma sum_map_pred_eq_sub {O : List ℕ} {n p : ℕ} (hO : IsPartitionOf O n p) :
    (O.map fun h ↦ h - 1).sum = n - p := by
  induction O generalizing n p with
  | nil =>
    have hlen := hO.length_eq
    have hsum := hO.sum_eq
    simp only [List.length_nil] at hlen
    simp only [List.sum_nil] at hsum
    subst hlen hsum; rfl
  | cons a L ih =>
    rcases p with _ | p
    · have hlen := hO.length_eq; simp at hlen
    · have ha : 1 ≤ a := hO.one_le List.mem_cons_self
      have hL : IsPartitionOf L (n - a) p := by
        refine ⟨?_, ?_, ?_⟩
        · have hlen := hO.length_eq; simp only [List.length_cons] at hlen; omega
        · intro x hx; exact hO.one_le (List.mem_cons_of_mem a hx)
        · have hsum := hO.sum_eq; simp only [List.sum_cons] at hsum; omega
      have ih' := ih hL
      have hle : p ≤ n - a := hL.le_sum
      have ha_le : a ≤ n := by have hsum := hO.sum_eq; simp only [List.sum_cons] at hsum; omega
      simp only [List.map_cons, List.sum_cons, ih']
      omega

private lemma foldr_xor_replicate_zero (k : ℕ) :
    (List.replicate k 0).foldr (· ^^^ ·) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma foldr_xor_mod_two_eq_sum_mod_two :
    ∀ L : List ℕ, (L.map fun x ↦ x % 2).foldr (· ^^^ ·) 0 = L.sum % 2
  | [] => rfl
  | a :: L => by
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, foldr_xor_mod_two_eq_sum_mod_two L]
    have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hL : L.sum % 2 < 2 := Nat.mod_lt L.sum (by decide)
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
      rcases (by omega : L.sum % 2 = 0 ∨ L.sum % 2 = 1) with hb0 | hb0 <;>
      simp [Nat.add_mod, ha0, hb0]

/-- When `1 ∉ C`, `C` is nonempty, and every `d ∈ C` satisfies `1 ≤ d`, the single-pile
nim-sequence `cutGrundy C n` equals `(n - 1) / sInf C` for all `n ≥ 1`. -/
theorem cutGrundy_of_one_notMem {C : Set ℕ} (hCne : C.Nonempty) (hCpos : ∀ d ∈ C, 1 ≤ d)
    (h1 : 1 ∉ C) {n : ℕ} (hn : 1 ≤ n) : cutGrundy C n = (n - 1) / sInf C := by
  let c := sInf C
  have hc_mem : c ∈ C := Nat.sInf_mem hCne
  have hc_ge2 : 2 ≤ c := by
    have hc1 : 1 ≤ c := hCpos c hc_mem
    have hcne1 : c ≠ 1 := fun heq ↦ h1 (heq ▸ hc_mem)
    omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine cutGrundy_eq_iff.mpr ⟨fun O ⟨d, hdC, hd1, hO⟩ ↦ ?_, fun b hb ↦ ?_⟩
    · have hcd : c ≤ d := Nat.sInf_le hdC
      have hdn : d + 1 ≤ n := hO.le_sum
      have hcongr : optionNimVal C O = (O.map fun h ↦ (h - 1) / c).foldr (· ^^^ ·) 0 := by
        refine optionNimVal_congr_on fun x hx ↦ ?_
        exact ih x (hO.lt_of_mem (by omega) hx) (hO.one_le hx)
      rw [hcongr]
      have h1le : (O.map fun h ↦ (h - 1) / c).foldr (· ^^^ ·) 0 ≤ (n - (d + 1)) / c := by
        refine le_trans (foldr_xor_le_sum _) ?_
        rw [← sum_map_pred_eq_sub hO]
        exact sum_map_div_le_div_sum (by omega) O
      have h2le : (n - (d + 1)) / c ≤ (n - (c + 1)) / c :=
        Nat.div_le_div_right (by omega)
      have hsub : (n - (c + 1)) / c < (n - 1) / c := by
        rw [show n - 1 = (n - (c + 1)) + c by omega, Nat.add_div_right _ (by omega)]
        omega
      exact ne_of_lt (lt_of_le_of_lt (le_trans h1le h2le) hsub)
    · let q := (n - 1) / c
      let r := (n - 1) % c
      have hdiv : q * c + r = n - 1 := by
        simpa [q, r, Nat.mul_comm] using Nat.div_add_mod (n - 1) c
      have hr : r < c := Nat.mod_lt _ (by omega)
      have hbq : b < q := hb
      have hq1 : 1 ≤ q := by omega
      by_cases hpar : (q - 1 - b) % 2 = 0
      · let t := (q - 1 - b) / 2
        have ht : b + 2 * t = q - 1 := by dsimp [t]; omega
        let O : List ℕ := [b * c + r + 1, t * c + 1, t * c + 1] ++ List.replicate (c - 2) 1
        have hpart : IsPartitionOf O n (c + 1) := by
          refine ⟨by simp [O]; omega, fun h hh ↦ ?_, ?_⟩
          · simp only [O, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hh
            rcases hh with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega
          · simp only [O, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
              List.sum_replicate, smul_eq_mul, Nat.mul_one]
            have hqc : (q - 1) * c + c = q * c := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
            have hc2 : c - 2 + 2 = c := by omega
            calc b * c + r + 1 + (t * c + 1 + (t * c + 1)) + (c - 2)
                = (b + 2 * t) * c + (c - 2 + 2) + r + 1 := by ring
              _ = ((q - 1) * c + c) + r + 1 := by rw [ht, hc2]
              _ = q * c + r + 1 := by rw [hqc]
              _ = n := by omega
        refine ⟨O, ⟨c, hc_mem, by omega, hpart⟩, ?_⟩
        · have hmap : O.map (cutGrundy C) = [b, t, t] ++ List.replicate (c - 2) 0 := by
            rw [List.map_congr_left (fun h hh ↦ ih h (hpart.lt_of_mem (by omega) hh)
              (hpart.one_le hh))]
            simp only [O, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
            congr 1
            · congr 1
              · rw [show b * c + r + 1 - 1 = r + b * c by omega,
                  Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
              · congr 1
                · rw [show t * c + 1 - 1 = t * c by omega, Nat.mul_div_left _ (by omega)]
                · congr 1
                  rw [show t * c + 1 - 1 = t * c by omega, Nat.mul_div_left _ (by omega)]
            · simp
          change (O.map (cutGrundy C)).foldr (· ^^^ ·) 0 = b
          rw [hmap, List.foldr_append, foldr_xor_replicate_zero]
          simp
      · have hq2 : 2 ≤ q := by omega
        let t := (q - 2 - b) / 2
        have ht : b + 2 * t = q - 2 := by dsimp [t]; omega
        let O : List ℕ := [b * c + r + 1, t * c + c, t * c + 2] ++ List.replicate (c - 2) 1
        have hpart : IsPartitionOf O n (c + 1) := by
          refine ⟨by simp [O]; omega, fun h hh ↦ ?_, ?_⟩
          · simp only [O, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hh
            rcases hh with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega
          · simp only [O, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
              List.sum_replicate, smul_eq_mul, Nat.mul_one]
            have hqc : (q - 2) * c + 2 * c = q * c := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq2]
            have hc2 : c - 2 + 2 = c := by omega
            calc b * c + r + 1 + (t * c + c + (t * c + 2)) + (c - 2)
                = (b + 2 * t) * c + c + (c - 2 + 2) + r + 1 := by ring
              _ = ((q - 2) * c + 2 * c) + r + 1 := by rw [ht, hc2]; ring
              _ = q * c + r + 1 := by rw [hqc]
              _ = n := by omega
        refine ⟨O, ⟨c, hc_mem, by omega, hpart⟩, ?_⟩
        · have hmap : O.map (cutGrundy C) = [b, t, t] ++ List.replicate (c - 2) 0 := by
            rw [List.map_congr_left (fun h hh ↦ ih h (hpart.lt_of_mem (by omega) hh)
              (hpart.one_le hh))]
            simp only [O, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
            congr 1
            · congr 1
              · rw [show b * c + r + 1 - 1 = r + b * c by omega,
                  Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
              · congr 1
                · rw [show t * c + c - 1 = (c - 1) + t * c by omega,
                    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                · congr 1
                  rw [show t * c + 2 - 1 = 1 + t * c by omega,
                    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            · simp
          change (O.map (cutGrundy C)).foldr (· ^^^ ·) 0 = b
          rw [hmap, List.foldr_append, foldr_xor_replicate_zero]
          simp

/-- When `1 ∈ C` and every `d ∈ C` is odd, `cutGrundy C n = (n - 1) % 2` for all `n ≥ 1`. -/
theorem cutGrundy_of_one_mem_forall_odd {C : Set ℕ} (h1 : 1 ∈ C) (hodd : ∀ d ∈ C, Odd d)
    {n : ℕ} (hn : 1 ≤ n) : cutGrundy C n = (n - 1) % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine cutGrundy_eq_iff.mpr ⟨fun O ⟨d, hdC, hd1, hO⟩ ↦ ?_, fun b hb ↦ ?_⟩
    · have hcongr : optionNimVal C O = (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 :=
        optionNimVal_congr_on fun x hx ↦ ih x (hO.lt_of_mem (by omega) hx) (hO.one_le hx)
      rw [hcongr, show (O.map fun h ↦ (h - 1) % 2) = (O.map fun h ↦ h - 1).map (· % 2) by
        simp [List.map_map], foldr_xor_mod_two_eq_sum_mod_two, sum_map_pred_eq_sub hO]
      obtain ⟨k, rfl⟩ := hodd d hdC
      have hdn : 2 * k + 2 ≤ n := by have := hO.le_sum; omega
      have hsub : (n - (2 * k + 1 + 1)) % 2 = n % 2 := by
        rw [show n - (2 * k + 1 + 1) = n - 2 * (k + 1) by omega]
        have heq : n = (n - 2 * (k + 1)) + 2 * (k + 1) := by omega
        conv_rhs => rw [heq, Nat.add_mul_mod_self_left]
      rw [hsub]
      omega
    · have hb0 : b = 0 := by omega
      have hpar : (n - 1) % 2 = 1 := by omega
      have hn2 : 2 ≤ n := by omega
      refine ⟨[1, n - 1], ⟨1, h1, le_rfl, ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
      · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> omega
      · rw [optionNimVal_cons, cutGrundy_one, optionNimVal_singleton,
          ih (n - 1) (by omega) (by omega), Nat.zero_xor, hb0]
        omega

/-- When `{1, 2, 3} ⊆ C` and every `d ∈ C` satisfies `1 ≤ d`, `cutGrundy C n = n - 1` for all
`n ≥ 1`. -/
theorem cutGrundy_of_one_two_three_subset {C : Set ℕ} (hsub : ({1, 2, 3} : Set ℕ) ⊆ C)
    (hCpos : ∀ d ∈ C, 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) : cutGrundy C n = n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine cutGrundy_eq_iff.mpr ⟨fun O hopt ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨d, hdC, hO⟩ := (isCutOption_iff_of_pos hCpos).mp (mem_cutOptions_iff.mp hopt)
      have hd1 : 1 ≤ d := hCpos d hdC
      have hdn : d + 1 ≤ n := hO.le_sum
      have hcongr : optionNimVal C O = (O.map fun h ↦ h - 1).foldr (· ^^^ ·) 0 :=
        optionNimVal_congr_on fun x hx ↦ ih x (hO.lt_of_mem (by omega) hx) (hO.one_le hx)
      rw [hcongr]
      have hle : (O.map fun h ↦ h - 1).foldr (· ^^^ ·) 0 ≤ n - (d + 1) :=
        le_trans (foldr_xor_le_sum _) (by rw [sum_map_pred_eq_sub hO])
      exact ne_of_lt (by omega)
    · have hn2 : 2 ≤ n := by omega
      by_cases hb1 : b = n - 2
      · refine ⟨[n - 1, 1], ⟨1, hsub (by simp), le_rfl, ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
        · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> omega
        · rw [optionNimVal_cons, optionNimVal_singleton, cutGrundy_one, Nat.xor_zero,
            ih (n - 1) (by omega) (by omega), hb1]
          omega
      · have hn3 : 3 ≤ n := by omega
        by_cases hpar : (n - 3 - b) % 2 = 0
        · let t := (n - 3 - b) / 2
          have ht : b + 2 * t + 3 = n := by dsimp [t]; omega
          refine ⟨[b + 1, t + 1, t + 1], ⟨2, hsub (by simp), by decide,
            ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
          · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl | rfl <;> omega
          · rw [optionNimVal_cons, optionNimVal_cons, optionNimVal_singleton,
              ih (b + 1) (by omega) (by omega), ih (t + 1) (by omega) (by omega)]
            simp
        · have hn4 : 4 ≤ n := by omega
          let t := (n - 4 - b) / 2
          have ht : b + 2 * t + 4 = n := by dsimp [t]; omega
          refine ⟨[b + 1, t + 1, t + 1, 1], ⟨3, hsub (by simp), by decide,
            ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
          · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl | rfl | rfl <;> omega
          · rw [optionNimVal_cons, optionNimVal_cons, optionNimVal_cons, optionNimVal_singleton,
              cutGrundy_one, ih (b + 1) (by omega) (by omega), ih (t + 1) (by omega) (by omega)]
            simp

private lemma one_three_val_mul_add {c k r : ℕ} (hc : 1 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    (k * (2 * c) + r - 1) % 2 + 2 * ((k * (2 * c) + r - 1) / (2 * c)) = 2 * k + (r - 1) % 2 := by
  have h1 : k * (2 * c) + r - 1 = (r - 1) + k * (2 * c) := by omega
  rw [h1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
    show k * (2 * c) = 2 * (k * c) by ring, Nat.add_mul_mod_self_left]
  omega

private lemma two_mul_add_mod_two_xor {k₁ k₂ a₁ a₂ : ℕ} (ha₁ : a₁ < 2) (ha₂ : a₂ < 2) :
    (2 * k₁ + a₁) ^^^ (2 * k₂ + a₂) = 2 * (k₁ ^^^ k₂) + (a₁ ^^^ a₂) := by
  have h := mul_two_pow_add_xor (k₁ := k₁) (k₂ := k₂) (t := 1) ha₁ ha₂
  simpa [Nat.mul_comm] using h

private lemma foldr_xor_two_mul_add_mod_two {c : ℕ} (hc : 1 ≤ c) :
    ∀ L : List ℕ,
      (L.map fun h ↦ (h - 1) % 2 + 2 * ((h - 1) / (2 * c))).foldr (· ^^^ ·) 0 =
        2 * (L.map fun h ↦ (h - 1) / (2 * c)).foldr (· ^^^ ·) 0 +
          (L.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 ∧
      (L.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 < 2
  | [] => ⟨rfl, by decide⟩
  | h :: L => by
    obtain ⟨ih1, ih2⟩ := foldr_xor_two_mul_add_mod_two hc L
    simp only [List.map_cons, List.foldr_cons, ih1]
    have hm : (h - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨?_, Nat.xor_lt_two_pow (n := 1) hm ih2⟩
    rw [Nat.add_comm ((h - 1) % 2) (2 * ((h - 1) / (2 * c))),
      two_mul_add_mod_two_xor hm ih2]

/-- For `1 ≤ c`, `cutGrundy {1, 3, 2 * c} n = (n - 1) % 2 + 2 * ((n - 1) / (2 * c))` for all
`n ≥ 1`. -/
theorem cutGrundy_one_three_two_mul {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    cutGrundy {1, 3, 2 * c} n = (n - 1) % 2 + 2 * ((n - 1) / (2 * c)) := by
  let f : ℕ → ℕ := fun x ↦ (x - 1) % 2 + 2 * ((x - 1) / (2 * c))
  change cutGrundy {1, 3, 2 * c} n = f n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine cutGrundy_eq_iff.mpr ⟨fun O ⟨d, hdC, hd1, hO⟩ ↦ ?_, fun b hb ↦ ?_⟩
    · have hcongr : optionNimVal {1, 3, 2 * c} O = (O.map f).foldr (· ^^^ ·) 0 :=
        optionNimVal_congr_on fun x hx ↦ ih x (hO.lt_of_mem (by omega) hx) (hO.one_le hx)
      rw [hcongr]
      obtain ⟨hdecomp, hlt2⟩ := foldr_xor_two_mul_add_mod_two hc O
      rw [hdecomp]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdC
      rcases hdC with rfl | rfl | rfl
      · intro heq
        have h1 := congrArg (· % 2) heq
        have hsum_mod : (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 = (n - 2) % 2 := by
          rw [show (O.map fun h ↦ (h - 1) % 2) = (O.map fun h ↦ h - 1).map (· % 2) by
            simp [List.map_map], foldr_xor_mod_two_eq_sum_mod_two, sum_map_pred_eq_sub hO]
        have h2 : (2 * (O.map fun h ↦ (h - 1) / (2 * c)).foldr (· ^^^ ·) 0 +
            (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0) % 2 = n % 2 := by
          rw [Nat.mul_add_mod, hsum_mod, Nat.mod_mod]
          have hdn : 2 ≤ n := hO.le_sum
          have heq_n : n = (n - 2) + 2 := by omega
          conv_rhs => rw [heq_n, Nat.add_mod_right]
        have hf : f n % 2 = (n - 1) % 2 := by
          dsimp [f]; rw [Nat.add_comm, Nat.mul_add_mod]; exact Nat.mod_mod _ 2
        rw [h2, hf] at h1; omega
      · intro heq
        have h1 := congrArg (· % 2) heq
        have hsum_mod : (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 = (n - 4) % 2 := by
          rw [show (O.map fun h ↦ (h - 1) % 2) = (O.map fun h ↦ h - 1).map (· % 2) by
            simp [List.map_map], foldr_xor_mod_two_eq_sum_mod_two, sum_map_pred_eq_sub hO]
        have h2 : (2 * (O.map fun h ↦ (h - 1) / (2 * c)).foldr (· ^^^ ·) 0 +
            (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0) % 2 = n % 2 := by
          rw [Nat.mul_add_mod, hsum_mod, Nat.mod_mod]
          have hdn : 4 ≤ n := hO.le_sum
          have heq_n : n = (n - 4) + 2 * 2 := by omega
          conv_rhs => rw [heq_n, Nat.add_mul_mod_self_left]
        have hf : f n % 2 = (n - 1) % 2 := by
          dsimp [f]; rw [Nat.add_comm, Nat.mul_add_mod]; exact Nat.mod_mod _ 2
        rw [h2, hf] at h1; omega
      · have hdn : 2 * c + 1 ≤ n := hO.le_sum
        have hkle : (O.map fun h ↦ (h - 1) / (2 * c)).foldr (· ^^^ ·) 0 ≤
            (n - (2 * c + 1)) / (2 * c) := by
          refine le_trans (foldr_xor_le_sum _) ?_
          rw [← sum_map_pred_eq_sub hO]
          exact sum_map_div_le_div_sum (by omega) O
        have hq : (n - (2 * c + 1)) / (2 * c) + 1 = (n - 1) / (2 * c) := by
          rw [show n - 1 = (n - (2 * c + 1)) + 2 * c by omega, Nat.add_div_right _ (by omega)]
        have hlt_f : 2 * (O.map fun h ↦ (h - 1) / (2 * c)).foldr (· ^^^ ·) 0 +
            (O.map fun h ↦ (h - 1) % 2).foldr (· ^^^ ·) 0 < f n := by
          dsimp [f]; omega
        exact ne_of_lt hlt_f
    · let q := (n - 1) / (2 * c)
      let s := (n - 1) % (2 * c)
      have hdiv : q * (2 * c) + s = n - 1 := by
        simpa [q, s, Nat.mul_comm] using Nat.div_add_mod (n - 1) (2 * c)
      have hs : s < 2 * c := Nat.mod_lt _ (by omega)
      have hf_eq : f n = s % 2 + 2 * q := by
        dsimp [f]
        have h1 : (n - 1) % 2 = s % 2 := by
          rw [← hdiv, Nat.add_comm, Nat.mul_comm q (2 * c),
            show 2 * c * q = 2 * (c * q) by ring, Nat.add_mul_mod_self_left]
        rw [h1]
      let m := b / 2
      let u := b % 2
      have hbm : 2 * m + u = b := Nat.div_add_mod b 2
      have hu : u < 2 := Nat.mod_lt b (by decide)
      rw [hf_eq] at hb
      by_cases hmq : m = q
      · have hu0 : u = 0 := by omega
        have hs1 : s % 2 = 1 := by omega
        have hspos : 1 ≤ s := by omega
        have hn2 : 2 ≤ n := by omega
        refine ⟨[1, n - 1], ⟨1, by simp, le_rfl, ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
        · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> omega
        · rw [optionNimVal_cons, cutGrundy_one, optionNimVal_singleton,
            ih (n - 1) (by omega) (by omega), Nat.zero_xor]
          dsimp [f]
          have hsub : n - 1 - 1 = (s - 1) + q * (2 * c) := by omega
          rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
            show q * (2 * c) = 2 * (q * c) by ring, Nat.add_mul_mod_self_left]
          omega
      · have hmlt : m < q := by omega
        have hq1 : 1 ≤ q := by omega
        by_cases hus : u = s % 2
        · by_cases hpar : (q - 1 - m) % 2 = 0
          · let t := (q - 1 - m) / 2
            have ht : m + 2 * t = q - 1 := by dsimp [t]; omega
            let O : List ℕ :=
              [m * (2 * c) + (s + 1), t * (2 * c) + 1, t * (2 * c) + 1] ++
                List.replicate (2 * c - 2) 1
            have hpart : IsPartitionOf O n (2 * c + 1) := by
              refine ⟨by simp [O]; omega, fun h hh ↦ ?_, ?_⟩
              · simp only [O, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  List.mem_replicate] at hh
                rcases hh with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega
              · simp only [O, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
                  List.sum_replicate, smul_eq_mul, Nat.mul_one]
                have hqc : (q - 1) * (2 * c) + 2 * c = q * (2 * c) := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
                have h2c : 2 * c - 2 + 2 = 2 * c := by omega
                calc m * (2 * c) + (s + 1) + (t * (2 * c) + 1 + (t * (2 * c) + 1)) +
                      (2 * c - 2)
                    = (m + 2 * t) * (2 * c) + (2 * c - 2 + 2) + s + 1 := by ring
                  _ = ((q - 1) * (2 * c) + 2 * c) + s + 1 := by rw [ht, h2c]
                  _ = q * (2 * c) + s + 1 := by rw [hqc]
                  _ = n := by omega
            refine ⟨O, ⟨2 * c, by simp, by omega, hpart⟩, ?_⟩
            rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
              (hpart.one_le hx))]
            have hmap : O.map f = [2 * m + s % 2, 2 * t, 2 * t] ++
                List.replicate (2 * c - 2) 0 := by
              simp only [O, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
              congr 1
              · congr 1
                · exact one_three_val_mul_add hc (by omega) (by omega)
                · congr 1
                  · exact one_three_val_mul_add hc (by omega) (by omega)
                  · congr 1
                    exact one_three_val_mul_add hc (by omega) (by omega)
              · congr 1; dsimp [f]; simp
            rw [hmap, List.foldr_append, foldr_xor_replicate_zero]
            simp only [List.foldr_cons, List.foldr_nil, Nat.xor_zero]
            rw [Nat.xor_self, Nat.xor_zero]; omega
          · have hm2 : m + 2 ≤ q := by omega
            have hq2 : 2 ≤ q := by omega
            let t := (q - 2 - m) / 2
            have ht : m + 2 * t = q - 2 := by dsimp [t]; omega
            let O : List ℕ :=
              [m * (2 * c) + (s + 1), t * (2 * c) + 2 * c, t * (2 * c) + 2] ++
                List.replicate (2 * c - 2) 1
            have hpart : IsPartitionOf O n (2 * c + 1) := by
              refine ⟨by simp [O]; omega, fun h hh ↦ ?_, ?_⟩
              · simp only [O, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  List.mem_replicate] at hh
                rcases hh with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega
              · simp only [O, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
                  List.sum_replicate, smul_eq_mul, Nat.mul_one]
                have hqc : (q - 2) * (2 * c) + 2 * (2 * c) = q * (2 * c) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hq2]
                have h2c : 2 * c - 2 + 2 = 2 * c := by omega
                calc m * (2 * c) + (s + 1) + (t * (2 * c) + 2 * c + (t * (2 * c) + 2)) +
                      (2 * c - 2)
                    = (m + 2 * t) * (2 * c) + 2 * c + (2 * c - 2 + 2) + s + 1 := by ring
                  _ = ((q - 2) * (2 * c) + 2 * (2 * c)) + s + 1 := by rw [ht, h2c]; ring
                  _ = q * (2 * c) + s + 1 := by rw [hqc]
                  _ = n := by omega
            refine ⟨O, ⟨2 * c, by simp, by omega, hpart⟩, ?_⟩
            rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
              (hpart.one_le hx))]
            have hmap : O.map f = [2 * m + s % 2, 2 * t + 1, 2 * t + 1] ++
                List.replicate (2 * c - 2) 0 := by
              simp only [O, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
              congr 1
              · congr 1
                · exact one_three_val_mul_add hc (by omega) (by omega)
                · congr 1
                  · have h1 := one_three_val_mul_add (k := t) hc (r := 2 * c) (by omega) le_rfl
                    have hodd : (2 * c - 1) % 2 = 1 := by omega
                    exact h1.trans (by omega)
                  · congr 1
                    exact one_three_val_mul_add hc (r := 2) (by decide) (by omega)
              · congr 1; dsimp [f]; simp
            rw [hmap, List.foldr_append, foldr_xor_replicate_zero]
            simp only [List.foldr_cons, List.foldr_nil, Nat.xor_zero]
            rw [Nat.xor_self, Nat.xor_zero]; omega
        · have hus_eq : u = (s + 1) % 2 := by omega
          by_cases hpar : (q - m) % 2 = 0
          · have hm2 : m + 2 ≤ q := by omega
            have hq2 : 2 ≤ q := by omega
            let t := (q - 2 - m) / 2
            have ht : m + 2 * t = q - 2 := by dsimp [t]; omega
            by_cases hs0 : s = 0
            · have hu1 : u = 1 := by omega
              let O : List ℕ :=
                [m * (2 * c) + 2 * c, t * (2 * c) + (2 * c - 1), t * (2 * c) + 1, 1]
              have hpart : IsPartitionOf O n 4 := by
                refine ⟨rfl, fun h hh ↦ ?_, ?_⟩
                · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hh
                  rcases hh with rfl | rfl | rfl | rfl <;> omega
                · simp only [O, List.sum_cons, List.sum_nil, Nat.add_zero]
                  have hqc : (q - 2) * (2 * c) + 2 * (2 * c) = q * (2 * c) := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hq2]
                  have h2c : 2 * c - 1 + 1 = 2 * c := by omega
                  calc m * (2 * c) + 2 * c + (t * (2 * c) + (2 * c - 1) + (t * (2 * c) + 1 + 1))
                      = (m + 2 * t) * (2 * c) + 2 * c + (2 * c - 1 + 1) + 1 := by ring
                    _ = ((q - 2) * (2 * c) + 2 * (2 * c)) + 1 := by rw [ht, h2c]; ring
                    _ = q * (2 * c) + 1 := by rw [hqc]
                    _ = n := by omega
              refine ⟨O, ⟨3, by simp, by decide, hpart⟩, ?_⟩
              rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
                (hpart.one_le hx))]
              have hf1 : f (m * (2 * c) + 2 * c) = 2 * m + 1 := by
                have h1 := one_three_val_mul_add (k := m) hc (r := 2 * c) (by omega) le_rfl
                have hodd : (2 * c - 1) % 2 = 1 := by omega
                exact h1.trans (by omega)
              have hf2 : f (t * (2 * c) + (2 * c - 1)) = 2 * t := by
                have h1 := one_three_val_mul_add (k := t) hc (r := 2 * c - 1) (by omega) (by omega)
                have hev : (2 * c - 1 - 1) % 2 = 0 := by omega
                exact h1.trans (by omega)
              have hf3 : f (t * (2 * c) + 1) = 2 * t :=
                one_three_val_mul_add hc (r := 1) le_rfl (by omega)
              have hf4 : f 1 = 0 := by dsimp [f]; simp
              simp only [O, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                hf1, hf2, hf3, hf4, Nat.xor_zero]
              rw [Nat.xor_self, Nat.xor_zero]; omega
            · have hspos : 1 ≤ s := by omega
              let O : List ℕ := [m * (2 * c) + s, t * (2 * c) + 2 * c, t * (2 * c) + 2 * c, 1]
              have hpart : IsPartitionOf O n 4 := by
                refine ⟨rfl, fun h hh ↦ ?_, ?_⟩
                · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hh
                  rcases hh with rfl | rfl | rfl | rfl <;> omega
                · simp only [O, List.sum_cons, List.sum_nil, Nat.add_zero]
                  have hqc : (q - 2) * (2 * c) + 2 * (2 * c) = q * (2 * c) := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hq2]
                  calc m * (2 * c) + s + (t * (2 * c) + 2 * c + (t * (2 * c) + 2 * c + 1))
                      = (m + 2 * t) * (2 * c) + 2 * (2 * c) + s + 1 := by ring
                    _ = ((q - 2) * (2 * c) + 2 * (2 * c)) + s + 1 := by rw [ht]
                    _ = q * (2 * c) + s + 1 := by rw [hqc]
                    _ = n := by omega
              refine ⟨O, ⟨3, by simp, by decide, hpart⟩, ?_⟩
              rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
                (hpart.one_le hx))]
              have hf1 : f (m * (2 * c) + s) = 2 * m + u :=
                (one_three_val_mul_add hc hspos (by omega)).trans (by omega)
              have hf2 : f (t * (2 * c) + 2 * c) = 2 * t + 1 := by
                have h1 := one_three_val_mul_add (k := t) hc (r := 2 * c) (by omega) le_rfl
                have hodd : (2 * c - 1) % 2 = 1 := by omega
                exact h1.trans (by omega)
              have hf4 : f 1 = 0 := by dsimp [f]; simp
              simp only [O, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                hf1, hf2, hf4, Nat.xor_zero]
              rw [Nat.xor_self, Nat.xor_zero]; omega
          · by_cases hs0 : s = 0
            · have hu1 : u = 1 := by omega
              by_cases hc2 : 2 ≤ c
              · let t := (q - 1 - m) / 2
                have ht : m + 2 * t = q - 1 := by dsimp [t]; omega
                let O : List ℕ :=
                  [m * (2 * c) + (2 * c - 2), t * (2 * c) + 1, t * (2 * c) + 1, 1]
                have hpart : IsPartitionOf O n 4 := by
                  refine ⟨rfl, fun h hh ↦ ?_, ?_⟩
                  · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hh
                    rcases hh with rfl | rfl | rfl | rfl <;> omega
                  · simp only [O, List.sum_cons, List.sum_nil, Nat.add_zero]
                    have hqc : (q - 1) * (2 * c) + 2 * c = q * (2 * c) := by
                      rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
                    have h2c : 2 * c - 2 + 2 = 2 * c := by omega
                    calc m * (2 * c) + (2 * c - 2) + (t * (2 * c) + 1 + (t * (2 * c) + 1 + 1))
                        = (m + 2 * t) * (2 * c) + (2 * c - 2 + 2) + 1 := by ring
                      _ = ((q - 1) * (2 * c) + 2 * c) + 1 := by rw [ht, h2c]
                      _ = q * (2 * c) + 1 := by rw [hqc]
                      _ = n := by omega
                refine ⟨O, ⟨3, by simp, by decide, hpart⟩, ?_⟩
                rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
                  (hpart.one_le hx))]
                have hf1 : f (m * (2 * c) + (2 * c - 2)) = 2 * m + 1 := by
                  have h1 :=
                    one_three_val_mul_add (k := m) hc (r := 2 * c - 2) (by omega) (by omega)
                  have hodd : (2 * c - 2 - 1) % 2 = 1 := by omega
                  exact h1.trans (by omega)
                have hf2 : f (t * (2 * c) + 1) = 2 * t :=
                  one_three_val_mul_add hc (r := 1) le_rfl (by omega)
                have hf4 : f 1 = 0 := by dsimp [f]; simp
                simp only [O, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                  hf1, hf2, hf4, Nat.xor_zero]
                rw [Nat.xor_self, Nat.xor_zero]; omega
              · have hc1 : c = 1 := by omega
                subst hc1
                by_cases hmq1 : m = q - 1
                · refine ⟨[2 * m + 2, 1], ⟨1, by simp, le_rfl, ⟨rfl, ?_, by simp; omega⟩⟩, ?_⟩
                  · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
                    rcases hh with rfl | rfl <;> omega
                  · rw [optionNimVal_cons, optionNimVal_singleton, cutGrundy_one, Nat.xor_zero,
                      ih (2 * m + 2) (by omega) (by omega)]
                    dsimp [f]; omega
                · have hm3 : m + 3 ≤ q := by omega
                  let t := (q - 3 - m) / 2
                  have ht : m + 2 * t = q - 3 := by dsimp [t]; omega
                  let O : List ℕ := [2 * m + 2, 2 * t + 2, 2 * t + 2, 1]
                  have hpart : IsPartitionOf O n 4 := by
                    refine ⟨rfl, fun h hh ↦ ?_, ?_⟩
                    · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hh
                      rcases hh with rfl | rfl | rfl | rfl <;> omega
                    · simp only [O, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                  refine ⟨O, ⟨3, by simp, by decide, hpart⟩, ?_⟩
                  rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
                    (hpart.one_le hx))]
                  have hf1 : f (2 * m + 2) = 2 * m + 1 := by dsimp [f]; omega
                  have hf2 : f (2 * t + 2) = 2 * t + 1 := by dsimp [f]; omega
                  have hf4 : f 1 = 0 := rfl
                  simp only [O, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                    hf1, hf2, hf4, Nat.xor_zero]
                  rw [Nat.xor_self, Nat.xor_zero]; omega
            · have hspos : 1 ≤ s := by omega
              let t := (q - 1 - m) / 2
              have ht : m + 2 * t = q - 1 := by dsimp [t]; omega
              let O : List ℕ := [m * (2 * c) + s, t * (2 * c) + (2 * c - 1), t * (2 * c) + 1, 1]
              have hpart : IsPartitionOf O n 4 := by
                refine ⟨rfl, fun h hh ↦ ?_, ?_⟩
                · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hh
                  rcases hh with rfl | rfl | rfl | rfl <;> omega
                · simp only [O, List.sum_cons, List.sum_nil, Nat.add_zero]
                  have hqc : (q - 1) * (2 * c) + 2 * c = q * (2 * c) := by
                    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
                  have h2c : 2 * c - 1 + 1 = 2 * c := by omega
                  calc m * (2 * c) + s + (t * (2 * c) + (2 * c - 1) + (t * (2 * c) + 1 + 1))
                      = (m + 2 * t) * (2 * c) + (2 * c - 1 + 1) + s + 1 := by ring
                    _ = ((q - 1) * (2 * c) + 2 * c) + s + 1 := by rw [ht, h2c]
                    _ = q * (2 * c) + s + 1 := by rw [hqc]
                    _ = n := by omega
              refine ⟨O, ⟨3, by simp, by decide, hpart⟩, ?_⟩
              rw [optionNimVal_congr_on (fun x hx ↦ ih x (hpart.lt_of_mem (by omega) hx)
                (hpart.one_le hx))]
              have hf1 : f (m * (2 * c) + s) = 2 * m + u :=
                (one_three_val_mul_add hc hspos (by omega)).trans (by omega)
              have hf2 : f (t * (2 * c) + (2 * c - 1)) = 2 * t := by
                have h1 := one_three_val_mul_add (k := t) hc (r := 2 * c - 1) (by omega) (by omega)
                have hev : (2 * c - 1 - 1) % 2 = 0 := by omega
                exact h1.trans (by omega)
              have hf3 : f (t * (2 * c) + 1) = 2 * t :=
                one_three_val_mul_add hc (r := 1) le_rfl (by omega)
              have hf4 : f 1 = 0 := by dsimp [f]; simp
              simp only [O, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                hf1, hf2, hf3, hf4, Nat.xor_zero]
              rw [Nat.xor_self, Nat.xor_zero]; omega


/-- When `1 ∉ C`, `C` is nonempty, and every `d ∈ C` satisfies `1 ≤ d`, `cutGrundy C` is
arithmetic-periodic with period `sInf C` and saltus `1` (corresponding to `(0)^c(+1)`). -/
theorem isArithPeriodicWith_cutGrundy_of_one_notMem {C : Set ℕ} (hCne : C.Nonempty)
    (hCpos : ∀ d ∈ C, 1 ≤ d) (h1 : 1 ∉ C) :
    IsArithPeriodicWith (cutGrundy C) (sInf C) 1 := by
  have hc_mem : sInf C ∈ C := Nat.sInf_mem hCne
  have hc_pos : 0 < sInf C := hCpos _ hc_mem
  refine ⟨hc_pos, Nat.one_pos, fun n hn ↦ ?_⟩
  rw [cutGrundy_of_one_notMem hCne hCpos h1 (by omega),
    cutGrundy_of_one_notMem hCne hCpos h1 hn,
    show n + sInf C - 1 = (n - 1) + sInf C by omega, Nat.add_div_right _ hc_pos]

/-- When `{1, 2, 3} ⊆ C` and every `d ∈ C` satisfies `1 ≤ d`, `cutGrundy C` is arithmetic-periodic
with period `1` and saltus `1` (corresponding to `(0)(+1)`). -/
theorem isArithPeriodicWith_cutGrundy_of_one_two_three_subset {C : Set ℕ}
    (hsub : ({1, 2, 3} : Set ℕ) ⊆ C) (hCpos : ∀ d ∈ C, 1 ≤ d) :
    IsArithPeriodicWith (cutGrundy C) 1 1 := by
  refine ⟨Nat.one_pos, Nat.one_pos, fun n hn ↦ ?_⟩
  rw [cutGrundy_of_one_two_three_subset hsub hCpos (by omega),
    cutGrundy_of_one_two_three_subset hsub hCpos hn]
  omega

/-- For `1 ≤ c`, `cutGrundy {1, 3, 2 * c}` is arithmetic-periodic with period `2 * c` and saltus
`2` (corresponding to `(0, 1)^c(+2)`). -/
theorem isArithPeriodicWith_cutGrundy_one_three_two_mul {c : ℕ} (hc : 1 ≤ c) :
    IsArithPeriodicWith (cutGrundy {1, 3, 2 * c}) (2 * c) 2 := by
  refine ⟨by omega, by decide, fun n hn ↦ ?_⟩
  rw [cutGrundy_one_three_two_mul hc (by omega), cutGrundy_one_three_two_mul hc hn,
    show n + 2 * c - 1 = (n - 1) + 2 * c by omega,
    Nat.add_div_right _ (by omega),
    show (n - 1) + 2 * c = (n - 1) + 2 * c by rfl,
    show 2 * c = 2 * (1 * c) by ring, Nat.add_mul_mod_self_left]
  ring

end Papers.arxiv_2203_02457
