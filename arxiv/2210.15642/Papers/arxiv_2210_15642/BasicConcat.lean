module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.BasicRelations

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Unary multiplication and general concatenation over `basicConsts A`

This module continues `BasicRelations` by establishing the two remaining Halfon–Schnoebelen–Zetzsche
(2017) basic `Σ₁`-definable relations over `basicConsts A`:

* `sigma1_mult_unary`: unary multiplication on `a*` for `|A| ≥ 2` (needed both for Diophantine
  encodings and for `sigma1-pure` / `thm:magicConstantUndecidable`).
* `sigma1_concat_bin` and `sigma1_concat`: general concatenation `w = u ++ v` on `A*` for `|A| ≥ 3`.
-/

public section

namespace Papers.arxiv_2210_15642

section BasicConcat

variable {A : Type*}

private theorem append3_0 {m : ℕ} (v : Fin 3 → List A) (z : Fin m → List A) :
    Fin.append v z (0 : Fin (3 + m)) = v 0 := by
  convert Fin.append_left v z 0; ext; simp

private theorem append3_1 {m : ℕ} (v : Fin 3 → List A) (z : Fin m → List A) :
    Fin.append v z (1 : Fin (3 + m)) = v 1 := by
  convert Fin.append_left v z 1; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)]

private theorem append3_2 {m : ℕ} (v : Fin 3 → List A) (z : Fin m → List A) :
    Fin.append v z (2 : Fin (3 + m)) = v 2 := by
  convert Fin.append_left v z 2; ext; simp [Nat.mod_eq_of_lt (by omega : 2 < 3 + m)]

private theorem append3_3 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 1) → List A) :
    Fin.append v z (3 : Fin (3 + (m + 1))) = z 0 := by
  convert Fin.append_right v z 0; ext; simp [Nat.mod_eq_of_lt (by omega : 3 < 3 + (m + 1))]

private theorem append3_4 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 2) → List A) :
    Fin.append v z (4 : Fin (3 + (m + 2))) = z 1 := by
  convert Fin.append_right v z 1
  ext; simp [Nat.mod_eq_of_lt (by omega : 4 < 3 + (m + 2)),
    Nat.mod_eq_of_lt (by omega : 1 < m + 2)]

private theorem append3_5 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 3) → List A) :
    Fin.append v z (5 : Fin (3 + (m + 3))) = z 2 := by
  convert Fin.append_right v z 2
  ext; simp [Nat.mod_eq_of_lt (by omega : 5 < 3 + (m + 3)),
    Nat.mod_eq_of_lt (by omega : 2 < m + 3)]

private theorem append3_6 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 4) → List A) :
    Fin.append v z (6 : Fin (3 + (m + 4))) = z 3 := by
  convert Fin.append_right v z 3
  ext; simp [Nat.mod_eq_of_lt (by omega : 6 < 3 + (m + 4)),
    Nat.mod_eq_of_lt (by omega : 3 < m + 4)]

private theorem append3_7 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 5) → List A) :
    Fin.append v z (7 : Fin (3 + (m + 5))) = z 4 := by
  convert Fin.append_right v z 4
  ext; simp [Nat.mod_eq_of_lt (by omega : 7 < 3 + (m + 5)),
    Nat.mod_eq_of_lt (by omega : 4 < m + 5)]

private theorem append3_8 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 6) → List A) :
    Fin.append v z (8 : Fin (3 + (m + 6))) = z 5 := by
  convert Fin.append_right v z 5
  ext; simp [Nat.mod_eq_of_lt (by omega : 8 < 3 + (m + 6)),
    Nat.mod_eq_of_lt (by omega : 5 < m + 6)]

private theorem append3_9 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 7) → List A) :
    Fin.append v z (9 : Fin (3 + (m + 7))) = z 6 := by
  convert Fin.append_right v z 6
  ext; simp [Nat.mod_eq_of_lt (by omega : 9 < 3 + (m + 7)),
    Nat.mod_eq_of_lt (by omega : 6 < m + 7)]

private theorem append3_10 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 8) → List A) :
    Fin.append v z (10 : Fin (3 + (m + 8))) = z 7 := by
  convert Fin.append_right v z 7
  ext; simp [Nat.mod_eq_of_lt (by omega : 10 < 3 + (m + 8)),
    Nat.mod_eq_of_lt (by omega : 7 < m + 8)]

private theorem append3_11 {m : ℕ} (v : Fin 3 → List A) (z : Fin (m + 9) → List A) :
    Fin.append v z (11 : Fin (3 + (m + 9))) = z 8 := by
  convert Fin.append_right v z 8
  ext; simp [Nat.mod_eq_of_lt (by omega : 11 < 3 + (m + 9)),
    Nat.mod_eq_of_lt (by omega : 8 < m + 9)]

private theorem sigma1_reverse_args_concat {k : ℕ} {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith (basicConsts A) 1 R) :
    SigmaDefinableWith (basicConsts A) 1 (fun v => R (fun i => (v i).reverse)) :=
  SigmaDefinableWith.reverse_args (fun _ hw => by simpa [mem_basicConsts_iff] using hw) h

/-- Unary multiplication on `a*`: `x, y, z ∈ a* ∧ |z| = |x| * |y|` is `Σ₁`-definable over
`basicConsts A` whenever `a ≠ b` (Halfon–Schnoebelen–Zetzsche 2017). -/
theorem sigma1_mult_unary [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        v 0 ∈ Subalphabet ({a} : Set A) ∧ v 1 ∈ Subalphabet ({a} : Set A) ∧
        v 2 ∈ Subalphabet ({a} : Set A) ∧ (v 2).length = (v 0).length * (v 1).length) := by
  classical
  have := Fintype.ofFinite A
  have hcard : 2 ≤ Fintype.card A := by
    have : ({a, b} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    rwa [Finset.card_pair hab] at this
  have hAppendAstar : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        (∃ w₀, w₀ ∈ Subalphabet ({a, b} : Set A) ∧ v 0 = w₀ ++ [b]) ∧
        v 1 ∈ Subalphabet ({a} : Set A) ∧ v 2 ∈ Subalphabet ({a, b} : Set A) ∧
        v 2 = v 0 ++ v 1) := by
    have hBA : SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 1 → List A => v 0 ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [a, b].Sublist (v 0)) :=
      (sigma1_subalphabet ({a, b} : Set A)).and
        (SigmaDefinableWith.not_const_sublist_var ⟨[a, b], by simp [mem_basicConsts_iff]⟩ 0)
    let c0 := ((sigma1_append_letter_bin hab.symm).comp (k := 8) ![3, 0]).and
      (((sigma1_subalphabet ({a} : Set A)).comp (k := 8) ![1]).and
        ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 8) ![2]))
    let c1 := (SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (0 : Fin 8) 2).and
      (((sigma1_count_eq_unary hab).comp (k := 8) ![0, 4]).and
        (((sigma1_count_eq_unary hab).comp (k := 8) ![2, 5]).and
          ((sigma1_add_unary hab).comp (k := 8) ![4, 1, 5])))
    let c2 := ((sigma1_count_eq_unary hab.symm).comp (k := 8) ![0, 6]).and
      ((sigma1_count_eq_unary hab.symm).comp (k := 8) ![2, 6])
    let c3 := (hBA.comp (k := 8) ![7]).and
      (((sigma1_count_eq_unary hab.symm).comp (k := 8) ![7, 6]).and
        (((sigma1_count_eq_unary hab).comp (k := 8) ![7, 1]).and
          (SigmaDefinableWith.var_sublist 7 2)))
    refine (c0.and (c1.and (c2.and c3))).exists_append (k := 3) (m := 5) |>.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨⟨hw0, hw, hw_eq⟩, hx, hy⟩, ⟨hwy, ⟨_, hwa⟩, ⟨_, hya⟩, ⟨_, _, _, hadd⟩⟩,
        ⟨⟨_, hwb⟩, ⟨_, hyb⟩⟩, ⟨ht_ba, ⟨_, htb⟩, ⟨_, hta⟩, hty⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [append3_0, append3_1, append3_2, append3_3, append3_4, append3_5, append3_6,
        append3_7] at *
      have hw0' : z 0 ∈ Subalphabet ({a, b} : Set A) := by simpa [Set.pair_comm] using hw0
      have hw' : v 0 ∈ Subalphabet ({a, b} : Set A) := by simpa [Set.pair_comm] using hw
      refine ⟨⟨z 0, hw0', hw_eq⟩, hx, hy, ?_⟩
      obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 1)).mp hx
      obtain ⟨mb, ra, ht_eq⟩ := (subalphabet_pair_no_ba_iff hab.symm _).mp
        ⟨by simpa [Set.pair_comm] using ht_ba.1, ht_ba.2⟩
      have hmb : mb = (v 0).count b := by
        rw [ht_eq] at htb; simp [List.count_append, List.count_replicate, hab] at htb; omega
      have hra : ra = m := by
        rw [ht_eq, hm] at hta
        simpa [List.count_append, List.count_replicate, Ne.symm hab] using hta
      have hyb_eq : (v 2).count b = (v 0).count b := by omega
      rw [ht_eq, hmb, hra] at hty
      obtain ⟨p, hp, _⟩ := (replicate_b_a_sublist_iff_suffix hab hy hyb_eq).mp hty
      have hw_sub_p : (v 0).Sublist p := by
        rw [hw_eq] at hwy ⊢; rw [hp] at hwy
        exact sublist_append_left_of_not_mem_right
          (fun hx => hab (List.mem_replicate.mp hx).2.symm) hwy
      have hlp := congrArg List.length hp
      simp only [List.length_append, List.length_replicate] at hlp
      have hlen_w := length_eq_count_add_count_pair hab hw'
      have hlen_y := length_eq_count_add_count_pair hab hy
      have hya_eq : (v 2).count a = (v 0).count a + m := by
        rw [hm, List.length_replicate] at hadd; omega
      have hpeq : v 0 = p := hw_sub_p.eq_of_length (by omega)
      rw [hp, ← hpeq, hm]
    · rintro ⟨⟨w₀, hw0, hw_eq⟩, hx, hy, hvy⟩
      obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 1)).mp hx
      have hw : v 0 ∈ Subalphabet ({a, b} : Set A) := by
        rw [hw_eq]
        exact append_mem_subalphabet.mpr ⟨hw0, singleton_mem_subalphabet.mpr (Or.inr rfl)⟩
      let wa := List.replicate ((v 0).count a) a
      let ya := List.replicate ((v 2).count a) a
      let wb := List.replicate ((v 0).count b) b
      let t := List.replicate ((v 0).count b) b ++ List.replicate m a
      let z : Fin 5 → List A := ![w₀, wa, ya, wb, t]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = v 2 from Fin.append_left v z 2,
        show Fin.append v z 3 = w₀ from Fin.append_right v z 0,
        show Fin.append v z 4 = wa from Fin.append_right v z 1,
        show Fin.append v z 5 = ya from Fin.append_right v z 2,
        show Fin.append v z 6 = wb from Fin.append_right v z 3,
        show Fin.append v z 7 = t from Fin.append_right v z 4]
      have ht_ba : t ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [a, b].Sublist t := by
        have h := (subalphabet_pair_no_ba_iff hab.symm t).mpr ⟨(v 0).count b, m, rfl⟩
        exact ⟨by simpa [Set.pair_comm] using h.1, h.2⟩
      refine ⟨⟨⟨by simpa [Set.pair_comm] using hw0, by simpa [Set.pair_comm] using hw, hw_eq⟩,
          hx, hy⟩,
        ⟨by rw [hvy]; exact List.sublist_append_left _ _,
         ⟨(mem_star_singleton_iff a wa).mpr ⟨_, rfl⟩, by simp [wa]⟩,
         ⟨(mem_star_singleton_iff a ya).mpr ⟨_, rfl⟩, by simp [ya]⟩,
         ⟨(mem_star_singleton_iff a wa).mpr ⟨_, rfl⟩, hx,
          (mem_star_singleton_iff a ya).mpr ⟨_, rfl⟩,
          by simp [wa, ya, hvy, hm, List.count_append]⟩⟩,
        ⟨⟨(mem_star_singleton_iff b wb).mpr ⟨_, rfl⟩, by simp [wb]⟩,
         ⟨(mem_star_singleton_iff b wb).mpr ⟨_, rfl⟩,
          by rw [hvy, hm]; simp [wb, List.count_append, List.count_replicate, hab]⟩⟩,
        ⟨ht_ba,
         ⟨(mem_star_singleton_iff b wb).mpr ⟨_, rfl⟩,
          by simp [t, wb, List.count_append, List.count_replicate, hab]⟩,
         ⟨hx, by simp [t, hm, List.count_append, List.count_replicate, Ne.symm hab]⟩,
         (replicate_b_a_sublist_iff_suffix hab hy
            (by rw [hvy, hm]; simp [List.count_append, List.count_replicate, hab])).mpr
           ⟨v 0, by rw [hvy, hm], rfl⟩⟩⟩
  have hPrependAstar : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        (∃ w₀, w₀ ∈ Subalphabet ({a, b} : Set A) ∧ v 0 = [b] ++ w₀) ∧
        v 1 ∈ Subalphabet ({a} : Set A) ∧ v 2 ∈ Subalphabet ({a, b} : Set A) ∧
        v 2 = v 1 ++ v 0) := by
    refine (sigma1_reverse_args_concat hAppendAstar).of_iff fun v => ?_
    constructor
    · rintro ⟨⟨w₀, hw0, h0⟩, h1, h2, heq⟩
      refine ⟨⟨w₀.reverse, reverse_mem_subalphabet.mpr hw0, ?_⟩,
        reverse_mem_subalphabet.mp h1, reverse_mem_subalphabet.mp h2, ?_⟩
      · have := congrArg List.reverse h0; simpa [List.reverse_append] using this
      · have := congrArg List.reverse heq; simpa [List.reverse_append] using this
    · rintro ⟨⟨w₀, hw0, h0⟩, h1, h2, heq⟩
      refine ⟨⟨w₀.reverse, reverse_mem_subalphabet.mpr hw0, ?_⟩,
        reverse_mem_subalphabet.mpr h1, reverse_mem_subalphabet.mpr h2, ?_⟩
      · dsimp only; rw [h0, List.reverse_append]; rfl
      · dsimp only; rw [heq, List.reverse_append]
  let b0 := ((sigma1_subalphabet ({a} : Set A)).comp (k := 3) ![0]).and
    ((SigmaDefinableWith.var_eq_const (S := basicConsts A) (i := 1) (1 : Fin 3)
        ⟨[], by simp [mem_basicConsts_iff]⟩).and
      (SigmaDefinableWith.var_eq_const (2 : Fin 3) ⟨[], by simp [mem_basicConsts_iff]⟩))
  let m0 := (hAppendAstar.comp (k := 7) ![3, 0, 4]).and
    (((sigma1_append_letter_bin hab.symm).comp (k := 7) ![4, 6]).and
      (((sigma1_prepend_letter_bin hab.symm).comp (k := 7) ![3, 5]).and
        ((hPrependAstar.comp (k := 7) ![5, 0, 6]).and
          (((sigma1_count_eq_unary hab).comp (k := 7) ![3, 2]).and
            ((sigma1_count_eq hcard b a).comp (k := 7) ![3, 1])))))
  let m1 := ((sigma1_subalphabet ({a} : Set A)).comp (k := 3) ![1]).and
    (m0.exists_append (k := 3) (m := 4))
  refine (b0.or m1).of_iff fun v => ?_
  constructor
  · rintro (⟨hx, hy, hz⟩ | ⟨hy, u, ⟨⟨w₀, hw0, hw_eq⟩, hx, hwa_sub, hwa_eq⟩,
      ⟨_, _, h6_eq⟩, ⟨_, hbw_sub, hbw_eq⟩, ⟨_, _, _, h6_eq'⟩, ⟨hz, hw_a⟩, hw_b⟩)
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue] at *
      exact ⟨hx, by rw [hy]; exact nil_mem_subalphabet _, by rw [hz]; exact nil_mem_subalphabet _,
        by simp [hy, hz]⟩
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
        show Fin.append v u 1 = v 1 from Fin.append_left v u 1,
        show Fin.append v u 2 = v 2 from Fin.append_left v u 2,
        show Fin.append v u 3 = u 0 from Fin.append_right v u 0,
        show Fin.append v u 4 = u 1 from Fin.append_right v u 1,
        show Fin.append v u 5 = u 2 from Fin.append_right v u 2,
        show Fin.append v u 6 = u 3 from Fin.append_right v u 3] at *
      refine ⟨hx, hy, hz, ?_⟩
      obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 0)).mp hx
      obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp hy
      obtain ⟨r, hr⟩ := (mem_star_singleton_iff a (v 2)).mp hz
      have hcomm : u 0 ++ (v 0 ++ [b]) = (v 0 ++ [b]) ++ u 0 := by
        calc u 0 ++ (v 0 ++ [b]) = (u 0 ++ v 0) ++ [b] := (List.append_assoc _ _ _).symm
          _ = u 1 ++ [b] := by rw [hwa_eq]
          _ = u 3 := h6_eq.symm
          _ = v 0 ++ u 2 := h6_eq'
          _ = v 0 ++ ([b] ++ u 0) := by rw [hbw_eq]
          _ = (v 0 ++ [b]) ++ u 0 := (List.append_assoc _ _ _).symm
      have hprim : IsPrimitive (v 0 ++ [b]) := isPrimitive_of_count_eq_one (c := b) (by
        rw [hm]; simp [List.count_append, List.count_replicate, hab])
      obtain ⟨k, hk⟩ := (commute_primitive_iff hprim (u 0)).mp hcomm
      have hkb : (u 0).count b = k := by
        rw [hk, count_wordPow, hm]; simp [List.count_append, List.count_replicate, hab]
      have hka : (u 0).count a = k * m := by
        rw [hk, count_wordPow, hm]; simp [List.count_append, Ne.symm hab]
      have hvn : (v 1).count a = n := by rw [hn]; simp
      have hvr : (v 2).length = r := by rw [hr]; simp
      rw [hm, hn, hr]; simp only [List.length_replicate]
      have hk_eq : k = n := by omega
      rw [hk_eq, Nat.mul_comm] at hka
      omega
  · rintro ⟨hx, hy, hz, hlen⟩
    obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 0)).mp hx
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp hy
    obtain ⟨r, hr⟩ := (mem_star_singleton_iff a (v 2)).mp hz
    have hreq : r = m * n := by rw [hm, hn, hr] at hlen; simpa using hlen
    cases n with
    | zero =>
      left
      simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue]
      exact ⟨hx, hn, by rw [hr, hreq]; simp⟩
    | succ n' =>
      right
      refine ⟨hy, ?_⟩
      let w := wordPow (v 0 ++ [b]) (n' + 1)
      let wa := w ++ v 0
      let bw := [b] ++ w
      let both := wa ++ [b]
      have hx_ab : v 0 ∈ Subalphabet ({a, b} : Set A) :=
        Subalphabet.mono (fun _ h => Or.inl h) hx
      have hb_ab : [b] ∈ Subalphabet ({a, b} : Set A) := singleton_mem_subalphabet.mpr (Or.inr rfl)
      have hp : v 0 ++ [b] ∈ Subalphabet ({a, b} : Set A) :=
        append_mem_subalphabet.mpr ⟨hx_ab, hb_ab⟩
      have hw_sub : w ∈ Subalphabet ({a, b} : Set A) := wordPow_mem_subalphabet hp (n' + 1)
      have hw_ends : ∃ w₀, w₀ ∈ Subalphabet ({a, b} : Set A) ∧ w = w₀ ++ [b] := by
        refine ⟨wordPow (v 0 ++ [b]) n' ++ v 0,
          append_mem_subalphabet.mpr ⟨wordPow_mem_subalphabet hp n', hx_ab⟩, ?_⟩
        rw [show w = wordPow (v 0 ++ [b]) (n' + 1) from rfl, wordPow_succ', List.append_assoc]
      have hwa_sub : wa ∈ Subalphabet ({a, b} : Set A) :=
        append_mem_subalphabet.mpr ⟨hw_sub, hx_ab⟩
      have hbw_sub : bw ∈ Subalphabet ({a, b} : Set A) :=
        append_mem_subalphabet.mpr ⟨hb_ab, hw_sub⟩
      have hboth_sub : both ∈ Subalphabet ({a, b} : Set A) :=
        append_mem_subalphabet.mpr ⟨hwa_sub, hb_ab⟩
      have hboth_eq : both = v 0 ++ bw := by
        change (w ++ v 0) ++ [b] = v 0 ++ ([b] ++ w)
        rw [List.append_assoc, ← List.append_assoc (v 0) [b] w]
        exact (commute_primitive_iff (isPrimitive_of_count_eq_one (c := b)
          (by rw [hm]; simp [List.count_append, List.count_replicate, hab])) w).mpr ⟨n' + 1, rfl⟩
      let u : Fin 4 → List A := ![w, wa, bw, both]
      refine ⟨u, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
        show Fin.append v u 1 = v 1 from Fin.append_left v u 1,
        show Fin.append v u 2 = v 2 from Fin.append_left v u 2,
        show Fin.append v u 3 = w from Fin.append_right v u 0,
        show Fin.append v u 4 = wa from Fin.append_right v u 1,
        show Fin.append v u 5 = bw from Fin.append_right v u 2,
        show Fin.append v u 6 = both from Fin.append_right v u 3]
      refine ⟨⟨hw_ends, hx, hwa_sub, rfl⟩,
        ⟨by simpa [Set.pair_comm] using hwa_sub, by simpa [Set.pair_comm] using hboth_sub, rfl⟩,
        ⟨by simpa [Set.pair_comm] using hw_sub, by simpa [Set.pair_comm] using hbw_sub, rfl⟩,
        ⟨⟨w, hw_sub, rfl⟩, hx, hboth_sub, hboth_eq⟩,
        ⟨hz, by
          rw [show w = wordPow (v 0 ++ [b]) (n' + 1) from rfl, count_wordPow, hm, hr, hreq]
          simp [List.count_append, Ne.symm hab, Nat.mul_comm]⟩,
        by
          rw [show w = wordPow (v 0 ++ [b]) (n' + 1) from rfl, count_wordPow, hm, hn]
          simp [List.count_append, List.count_replicate, hab]⟩

/-- **Concatenation** on a binary subalphabet `{a, b}*` using a third letter `c ∉ {a, b}` is
`Σ₁`-definable over `basicConsts A`. -/
theorem sigma1_concat_bin [Finite A] {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ v 1 ∈ Subalphabet ({a, b} : Set A) ∧
        v 2 ∈ Subalphabet ({a, b} : Set A) ∧ v 2 = v 0 ++ v 1) := by
  classical
  have := Fintype.ofFinite A
  have hcard : 2 ≤ Fintype.card A := by
    have : ({a, b} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    rwa [Finset.card_pair hab] at this
  let s0 := ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 12) ![0]).and
    (((sigma1_subalphabet ({a, b} : Set A)).comp (k := 12) ![1]).and
      ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 12) ![2]))
  let s1 := ((sigma1_subalphabet ({a, b, c} : Set A)).comp (k := 12) ![3]).and
    ((SigmaDefinableWith.const_sublist_var ⟨[c], by simp [mem_basicConsts_iff]⟩ 3).and
      (SigmaDefinableWith.not_const_sublist_var ⟨[c, c], by simp [mem_basicConsts_iff]⟩ 3))
  let s2 := ((sigma1_append_letter hcard c).comp (k := 12) ![0, 4]).and
    (((sigma1_prepend_letter hcard c).comp (k := 12) ![1, 5]).and
      ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (4 : Fin 12) 3).and
        (SigmaDefinableWith.var_sublist 5 3)))
  let s3 := (((sigma1_count_eq_unary hab).comp (k := 12) ![0, 6]).and
      (((sigma1_count_eq_unary hab).comp (k := 12) ![1, 7]).and
        (((sigma1_count_eq_unary hab).comp (k := 12) ![3, 8]).and
          ((sigma1_add_unary hab).comp (k := 12) ![6, 7, 8])))).and
    (((sigma1_count_eq_unary hab.symm).comp (k := 12) ![0, 9]).and
      (((sigma1_count_eq_unary hab.symm).comp (k := 12) ![1, 10]).and
        (((sigma1_count_eq_unary hab.symm).comp (k := 12) ![3, 11]).and
          ((sigma1_add_unary hab.symm).comp (k := 12) ![9, 10, 11]))))
  let s4 := (sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 12) ![3, 2]
  refine ((s0.and (s1.and (s2.and (s3.and s4)))).exists_append (k := 3) (m := 9)).of_iff
    fun v => ?_
  constructor
  · rintro ⟨z, ⟨hu, hv, hw⟩, ⟨hz_sub, hzc1, hzc2⟩, ⟨huc_eq, hcv_eq, huc_z, hcv_z⟩,
      ⟨⟨⟨_, hua⟩, ⟨_, hva⟩, ⟨_, hza⟩, ⟨_, _, _, hadd_a⟩⟩,
       ⟨⟨_, hub⟩, ⟨_, hvb⟩, ⟨_, hzb⟩, ⟨_, _, _, hadd_b⟩⟩⟩, hproj⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
    rw [append3_0, append3_1, append3_2, append3_3, append3_4, append3_5, append3_6,
      append3_7, append3_8, append3_9, append3_10, append3_11] at *
    refine ⟨hu, hv, hw, ?_⟩
    have hz_cnt_c : (z 0).count c = 1 := by
      have h1 : 1 ≤ (z 0).count c := (replicate_sublist_iff c 1 _).mp hzc1
      have h2 : ¬ 2 ≤ (z 0).count c := fun h => hzc2 ((replicate_sublist_iff c 2 _).mpr h)
      omega
    have hsplit : ∃ p q : List A, z 0 = p ++ [c] ++ q ∧
        p ∈ Subalphabet ({a, b} : Set A) ∧ q ∈ Subalphabet ({a, b} : Set A) := by
      have hc_mem : c ∈ z 0 := List.count_pos_iff.mp (by omega)
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hc_mem
      have hpc : c ∉ p := by
        intro h; have := List.count_pos_iff.mpr h
        have hcnt := congrArg (List.count c) hpq
        simp [List.count_append] at hcnt; omega
      have hqc : c ∉ q := by
        intro h; have := List.count_pos_iff.mpr h
        have hcnt := congrArg (List.count c) hpq
        simp [List.count_append] at hcnt; omega
      refine ⟨p, q, by simpa [List.append_assoc] using hpq, ?_, ?_⟩
      · refine mem_subalphabet_iff.mpr fun x hx => ?_
        rcases mem_subalphabet_iff.mp hz_sub x (by rw [hpq]; simp [hx]) with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · subst x; exact absurd hx hpc
      · refine mem_subalphabet_iff.mpr fun x hx => ?_
        rcases mem_subalphabet_iff.mp hz_sub x (by rw [hpq]; simp [hx]) with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · subst x; exact absurd hx hqc
    obtain ⟨p, q, hpq, hp_sub, hq_sub⟩ := hsplit
    have hpc : c ∉ p := fun h => by
      rcases mem_subalphabet_iff.mp hp_sub c h with h1 | h2
      · exact hac h1.symm
      · exact hbc h2.symm
    have hqc : c ∉ q := fun h => by
      rcases mem_subalphabet_iff.mp hq_sub c h with h1 | h2
      · exact hac h1.symm
      · exact hbc h2.symm
    have hup : (v 0).Sublist p := by
      rw [huc_eq, hpq] at huc_z
      have hdrop : ∀ (u p q : List A),
          c ∉ q → (u ++ [c]).Sublist (p ++ [c] ++ q) → u.Sublist p := by
        intro u p q hqc' h
        induction p generalizing u with
        | nil =>
          simp only [List.nil_append, List.cons_append] at h
          cases u with
          | nil => exact List.nil_sublist _
          | cons x xs =>
            rw [List.cons_append] at h
            cases h with
            | cons _ h' => exact absurd (h'.subset (by simp)) hqc'
            | cons_cons _ h' => exact absurd (h'.subset (by simp)) hqc'
        | cons y ys ih =>
          cases u with
          | nil => exact List.nil_sublist _
          | cons x xs =>
            rw [List.cons_append, List.cons_append, List.cons_append] at h
            cases h with
            | cons _ h' => exact List.Sublist.cons y (ih (x :: xs) h')
            | cons_cons _ h' => exact List.Sublist.cons_cons y (ih xs h')
      exact hdrop (v 0) p q hqc huc_z
    have hvq : (v 1).Sublist q := by
      rw [hcv_eq, hpq] at hcv_z
      have hdrop : ∀ (v p q : List A),
          c ∉ p → ([c] ++ v).Sublist (p ++ [c] ++ q) → v.Sublist q := by
        intro v p q hpc' h
        induction p with
        | nil => simpa using h
        | cons y ys ih =>
          rw [List.cons_append, List.cons_append] at h
          cases h with
          | cons _ h' => exact ih (fun h => hpc' (List.mem_cons_of_mem _ h)) h'
          | cons_cons _ _ => exact absurd List.mem_cons_self hpc'
      exact hdrop (v 1) p q hpc hcv_z
    have hz_a_eq : (z 0).count a = p.count a + q.count a := by
      rw [hpq]; simp [List.count_append, hac.symm]
    have hz_b_eq : (z 0).count b = p.count b + q.count b := by
      rw [hpq]; simp [List.count_append, hbc.symm]
    have hlen_sum : p.length + q.length = (v 0).length + (v 1).length := by
      rw [length_eq_count_add_count_pair hab hp_sub, length_eq_count_add_count_pair hab hq_sub,
        length_eq_count_add_count_pair hab hu, length_eq_count_add_count_pair hab hv]
      omega
    have hpu : v 0 = p := hup.eq_of_length (by have := hup.length_le; have := hvq.length_le; omega)
    have hqv : v 1 = q := hvq.eq_of_length (by have := hup.length_le; have := hvq.length_le; omega)
    have hc_not : c ∉ ({a, b} : Set A) := by simp [hac.symm, hbc.symm]
    rw [hproj, hpq, proj_append, proj_append, proj_eq_self_of_mem_subalphabet hp_sub,
      proj_eq_self_of_mem_subalphabet hq_sub, proj_singleton_of_not_mem hc_not, List.append_nil,
      ← hpu, ← hqv]
  · rintro ⟨hu, hv, hw, hvw⟩
    let z0 := v 0 ++ [c] ++ v 1
    let uc := v 0 ++ [c]
    let cv := [c] ++ v 1
    let ua := List.replicate ((v 0).count a) a
    let va := List.replicate ((v 1).count a) a
    let za := List.replicate (z0.count a) a
    let ub := List.replicate ((v 0).count b) b
    let vb := List.replicate ((v 1).count b) b
    let zb := List.replicate (z0.count b) b
    let z : Fin 9 → List A := ![z0, uc, cv, ua, va, za, ub, vb, zb]
    refine ⟨z, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
      show Fin.append v z 2 = v 2 from Fin.append_left v z 2,
      show Fin.append v z 3 = z0 from Fin.append_right v z 0,
      show Fin.append v z 4 = uc from Fin.append_right v z 1,
      show Fin.append v z 5 = cv from Fin.append_right v z 2,
      show Fin.append v z 6 = ua from Fin.append_right v z 3,
      show Fin.append v z 7 = va from Fin.append_right v z 4,
      show Fin.append v z 8 = za from Fin.append_right v z 5,
      show Fin.append v z 9 = ub from Fin.append_right v z 6,
      show Fin.append v z 10 = vb from Fin.append_right v z 7,
      show Fin.append v z 11 = zb from Fin.append_right v z 8]
    have huc_not : c ∉ v 0 := fun h => by
      rcases mem_subalphabet_iff.mp hu c h with h1 | h2
      · exact hac h1.symm
      · exact hbc h2.symm
    have hvc_not : c ∉ v 1 := fun h => by
      rcases mem_subalphabet_iff.mp hv c h with h1 | h2
      · exact hac h1.symm
      · exact hbc h2.symm
    have hab_sub : ({a, b} : Set A) ⊆ ({a, b, c} : Set A) := fun _ hx => by
      rcases hx with rfl | rfl <;> simp
    have hz_sub : z0 ∈ Subalphabet ({a, b, c} : Set A) :=
      append_mem_subalphabet.mpr
        ⟨append_mem_subalphabet.mpr
          ⟨Subalphabet.mono hab_sub hu, singleton_mem_subalphabet.mpr (by simp)⟩,
         Subalphabet.mono hab_sub hv⟩
    have hzc_cnt : z0.count c = 1 := by
      simp [z0, List.count_append, List.count_eq_zero.mpr huc_not, List.count_eq_zero.mpr hvc_not]
    have hc_not : c ∉ ({a, b} : Set A) := by simp [hac.symm, hbc.symm]
    refine ⟨⟨hu, hv, hw⟩,
      ⟨hz_sub,
       (replicate_sublist_iff c 1 z0).mpr (by omega),
       fun h => by have := (replicate_sublist_iff c 2 z0).mp h; omega⟩,
      ⟨rfl, rfl,
       List.sublist_append_left (v 0 ++ [c]) (v 1),
       by rw [show z0 = v 0 ++ ([c] ++ v 1) by simp [z0]]; exact List.sublist_append_right _ _⟩,
      ⟨⟨⟨(mem_star_singleton_iff a ua).mpr ⟨_, rfl⟩, by simp [ua]⟩,
        ⟨(mem_star_singleton_iff a va).mpr ⟨_, rfl⟩, by simp [va]⟩,
        ⟨(mem_star_singleton_iff a za).mpr ⟨_, rfl⟩, by simp [za]⟩,
        ⟨(mem_star_singleton_iff a ua).mpr ⟨_, rfl⟩,
         (mem_star_singleton_iff a va).mpr ⟨_, rfl⟩,
         (mem_star_singleton_iff a za).mpr ⟨_, rfl⟩,
         by simp [ua, va, za, z0, List.count_append, hac.symm]⟩⟩,
       ⟨⟨(mem_star_singleton_iff b ub).mpr ⟨_, rfl⟩, by simp [ub]⟩,
        ⟨(mem_star_singleton_iff b vb).mpr ⟨_, rfl⟩, by simp [vb]⟩,
        ⟨(mem_star_singleton_iff b zb).mpr ⟨_, rfl⟩, by simp [zb]⟩,
        ⟨(mem_star_singleton_iff b ub).mpr ⟨_, rfl⟩,
         (mem_star_singleton_iff b vb).mpr ⟨_, rfl⟩,
         (mem_star_singleton_iff b zb).mpr ⟨_, rfl⟩,
         by simp [ub, vb, zb, z0, List.count_append, hbc.symm]⟩⟩⟩,
      by
        rw [hvw]
        simp only [z0, proj_append, proj_eq_self_of_mem_subalphabet hu,
          proj_eq_self_of_mem_subalphabet hv, proj_singleton_of_not_mem hc_not, List.append_nil]⟩

/-- **General concatenation** (`HalfonSZ17`, Section 3): for `|A| ≥ 3`, the ternary relation
`w = u ++ v` is `Σ₁`-definable over `basicConsts A`. -/
theorem sigma1_concat [Fintype A] (hcard : 3 ≤ Fintype.card A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A => v 2 = v 0 ++ v 1) := by
  classical
  have hcard2 : 2 ≤ Fintype.card A := by omega
  have hpair : ∀ a b : A, a ≠ b →
      SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 3 → List A =>
          proj ({a, b} : Set A) (v 2) = proj ({a, b} : Set A) (v 0 ++ v 1)) := by
    intro a b hab
    obtain ⟨c, hc⟩ : ∃ c : A, c ∈ Finset.univ ∧ c ∉ ({a, b} : Finset A) := by
      have hlt : ({a, b} : Finset A).card < Fintype.card A := by
        rw [Finset.card_pair hab]; omega
      exact Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hac : a ≠ c := Ne.symm hc.2.1
    have hbc : b ≠ c := Ne.symm hc.2.2
    have h := (((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 6) ![0, 3]).and
      (((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 6) ![1, 4]).and
        ((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 6) ![2, 5]))).and
      ((sigma1_concat_bin hab hac hbc).comp (k := 6) ![3, 4, 5])
    refine h.exists_append (k := 3) (m := 3) |>.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨h0, h1, h2⟩, ⟨_, _, _, hcat⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [append3_0, append3_1, append3_2, append3_3, append3_4, append3_5] at *
      rw [proj_append, ← h2, hcat, h0, h1]
    · intro heq
      let z : Fin 3 → List A := ![proj ({a, b} : Set A) (v 0), proj ({a, b} : Set A) (v 1),
        proj ({a, b} : Set A) (v 2)]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [append3_0, append3_1, append3_2, append3_3, append3_4, append3_5]
      dsimp only [z]
      exact ⟨⟨rfl, rfl, rfl⟩, proj_mem_subalphabet _ _, proj_mem_subalphabet _ _,
        proj_mem_subalphabet _ _, by rw [heq, proj_append]; rfl⟩
  have hAll : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        ∀ p ∈ (Finset.univ.filter fun p : A × A => p.1 ≠ p.2),
          proj ({p.1, p.2} : Set A) (v 2) = proj ({p.1, p.2} : Set A) (v 0 ++ v 1)) :=
    SigmaDefinableWith.finset_all _ fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
  refine hAll.of_iff fun v => ?_
  constructor
  · intro h
    refine eq_of_binary_proj hcard2 fun a b hab => ?_
    exact h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  · intro h p _; rw [h]

end BasicConcat

end Papers.arxiv_2210_15642
