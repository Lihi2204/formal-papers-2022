module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.Zeckendorf

import Mathlib.Tactic.Ring

/-!
# Place Value Systems for Generalized Zeckendorf Representations

Lean 4 formalization of the place-value characterization (`def:placeval`, `prop:placeval`,
`TreeStuff.tex`, lines 631–667) of Section 4 of Nathan Fox, *Connecting Slow Solutions to Nested
Recurrences with Linear Recurrent Sequences* (`arXiv:2203.09340v1`).

## Main declarations

* `evalPlaceVal`: place-value sum `∑ i=0..M, d_i * c_i` of an MSD-first digit
  list `d` with respect to weights `c : ℕ → ℕ`.
* `IsPlaceValueSeq`, `IsPlaceValueRep`: place-value sequence
  and place-value system predicates.
* `eq_seq_of_isPlaceValueSeq`, `isPlaceValueRep_iff`:
  uniqueness `c i = a_i` and exact characterization `k = 1 ∨ (k > 1 ∧ Λ = 2)`.
* `isPlaceValueRep_conolly`, `isPlaceValueRep_fib`,
  `not_isPlaceValueRep_ex1203`: concrete examples and counterexample.

## Source correspondence

*  (`TreeStuff.tex`, lines 631–637): `evalPlaceVal`, `IsPlaceValueSeq`,
  `IsPlaceValueRep`.
*  (`TreeStuff.tex`, lines 639–667): `eq_seq_of_isPlaceValueSeq`,
  `isPlaceValueRep_iff`.

## Formalization Notes

None in `def:placeval` / `prop:placeval` (relying on the repaired `M ≥ 0` `IsAZeckWord` from
`Papers/arxiv_2203_09340/Zeckendorf.lean` for `a_0 = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

section PlaceValue

/-- Place-value evaluation `∑ i=0..M, d_i * c_i` of an MSD-first digit list `d = [d_M, ..., d_0]`
against place values `c : ℕ → ℕ`. -/
def evalPlaceVal (c : ℕ → ℕ) (d : List ℕ) : ℕ :=
  ∑ i : Fin d.length, d[d.length - 1 - (i : ℕ)]'(by omega) * c i

/-- Definitional equality for `evalPlaceVal`. -/
theorem evalPlaceVal_def (c : ℕ → ℕ) (d : List ℕ) :
    evalPlaceVal c d = ∑ i : Fin d.length, d[d.length - 1 - (i : ℕ)]'(by omega) * c i := rfl

/-- `evalPlaceVal c [] = 0`. -/
@[simp] theorem evalPlaceVal_nil (c : ℕ → ℕ) : evalPlaceVal c [] = 0 := by
  simp [evalPlaceVal_def]

/-- `evalPlaceVal c [d] = d * c 0`. -/
theorem evalPlaceVal_singleton (c : ℕ → ℕ) (d : ℕ) : evalPlaceVal c [d] = d * c 0 := by
  simp [evalPlaceVal_def]

/-- Cons evaluation formula `evalPlaceVal c (h :: t) = h * c t.length + evalPlaceVal c t`. -/
@[simp] theorem evalPlaceVal_cons (c : ℕ → ℕ) (h : ℕ) (t : List ℕ) :
    evalPlaceVal c (h :: t) = h * c t.length + evalPlaceVal c t := by
  rw [evalPlaceVal_def, evalPlaceVal_def]
  simp only [List.length_cons]
  rw [Fin.sum_univ_castSucc]
  have hhead : (h :: t)[t.length + 1 - 1 - (Fin.last t.length : Fin (t.length + 1))] *
      c (Fin.last t.length) = h * c t.length := by simp
  have htail : ∑ i : Fin t.length,
      (h :: t)[t.length + 1 - 1 - (i.castSucc : Fin (t.length + 1))] * c i.castSucc =
      ∑ i : Fin t.length, t[t.length - 1 - (i : ℕ)] * c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < t.length := i.isLt
    have hidx : t.length + 1 - 1 - (i.castSucc : Fin (t.length + 1)) =
        (t.length - 1 - (i : ℕ)) + 1 := by simp only [Fin.val_castSucc]; omega
    have hget : (h :: t)[t.length + 1 - 1 - (i.castSucc : Fin (t.length + 1))] =
        t[t.length - 1 - (i : ℕ)] := by
      have aux : ∀ k (hk : k < (h :: t).length), k = (t.length - 1 - (i : ℕ)) + 1 →
          (h :: t)[k]'hk = t[t.length - 1 - (i : ℕ)] := by
        rintro _ _ rfl; rfl
      exact aux _ _ hidx
    rw [hget]; rfl
  rw [htail, hhead, add_comm]

/-- Prepending zeroes does not change `evalPlaceVal`. -/
@[simp] theorem evalPlaceVal_replicate_zero_append (c : ℕ → ℕ) (n : ℕ) (t : List ℕ) :
    evalPlaceVal c (List.replicate n 0 ++ t) = evalPlaceVal c t := by
  induction n with | zero => simp | succ n ih => simp [List.replicate_succ, ih]

/-- Evaluating `n` zeroes gives `0`. -/
@[simp] theorem evalPlaceVal_replicate_zero (c : ℕ → ℕ) (n : ℕ) :
    evalPlaceVal c (List.replicate n 0) = 0 := by
  simpa using evalPlaceVal_replicate_zero_append c n []

/-- Evaluating `[1] ++ replicate t 0` yields `c t`. -/
theorem evalPlaceVal_one_append_replicate_zero (c : ℕ → ℕ) (t : ℕ) :
    evalPlaceVal c ([1] ++ List.replicate t 0) = c t := by
  simp

/-- `c : ℕ → ℕ` is a place-value sequence for `a`. -/
def IsPlaceValueSeq (a : LinearRecSpec) (c : ℕ → ℕ) : Prop :=
  StrictMono c ∧ c 0 = 1 ∧ ∀ N, 1 ≤ N → N = evalPlaceVal c (aZeckRep a N).digits

/-- Definitional equality for `IsPlaceValueSeq`. -/
theorem isPlaceValueSeq_def (a : LinearRecSpec) (c : ℕ → ℕ) :
    IsPlaceValueSeq a c =
      (StrictMono c ∧ c 0 = 1 ∧ ∀ N, 1 ≤ N → N = evalPlaceVal c (aZeckRep a N).digits) := rfl

/-- The `a`-Zeckendorf representation is a place value system. -/
def IsPlaceValueRep (a : LinearRecSpec) : Prop := ∃ c : ℕ → ℕ, IsPlaceValueSeq a c

/-- Definitional equality for `IsPlaceValueRep`. -/
theorem isPlaceValueRep_def (a : LinearRecSpec) :
    IsPlaceValueRep a = ∃ c : ℕ → ℕ, IsPlaceValueSeq a c := rfl

/-- **Proposition  (uniqueness of place values):** `c i = a_i`. -/
theorem eq_seq_of_isPlaceValueSeq {a : LinearRecSpec} {c : ℕ → ℕ} (hc : IsPlaceValueSeq a c)
    (i : ℕ) : c i = a.seq i := by
  have hev := hc.2.2 (a.seq i) (a.one_le_seq i)
  rw [digits_aZeckRep_seq, evalPlaceVal_one_append_replicate_zero] at hev; exact hev.symm

private theorem isPlaceValueRep_imp_case {a : LinearRecSpec} (h : IsPlaceValueRep a) :
    a.order = 1 ∨ (1 < a.order ∧ a.totalLambda = 2) := by
  by_contra hnot
  have hord1 : 1 < a.order := by have := a.order_pos; omega
  have h3 : 3 ≤ a.totalLambda := by have := a.two_le_totalLambda; omega
  obtain ⟨c, hc⟩ := h
  have hc_seq : ∀ i : ℕ, c i = a.seq i := eq_seq_of_isPlaceValueSeq hc
  have hw_v : IsAZeckWord a [2, 0] :=
    ((isAZeckWord_singleton_iff a 2).mpr ⟨by omega, by omega⟩).append_zero
  set w : AZeckWord a := ⟨[2, 0], hw_v⟩
  have h1y_valid : ∀ y ∈ Finset.range (a.bigLambda 1), IsAZeckWord a [1, y] := fun y hy ↦ by
    rw [isAZeckWord_cons_iff]
    exact ⟨one_pos, lt_of_lt_of_le one_lt_two a.two_le_totalLambda,
      by simp [Finset.mem_range.mp hy]⟩
  let img1 : Finset (AZeckWord a) :=
    (Finset.range (a.bigLambda 1)).attach.image fun y ↦ ⟨[1, y.1], h1y_valid y.1 y.2⟩
  have hset : (wordFinsetLe a w.digits.length).filter (· < w) = wordFinsetLe a 1 ∪ img1 := by
    ext u
    simp only [Finset.mem_filter, mem_wordFinsetLe, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, img1]
    constructor
    · rintro ⟨_, hult⟩
      rcases (AZeckWord.lt_iff u w).mp hult with hlt | ⟨heq, hlex⟩
      · exact Or.inl (by change u.digits.length < 2 at hlt; omega)
      · right; obtain ⟨d₁, tl, hdtl⟩ := List.exists_cons_of_ne_nil u.isAZeck.ne_nil
        change u.digits.length = 2 at heq; rw [hdtl, List.length_cons] at heq
        obtain ⟨d₀, rfl⟩ := List.length_eq_one_iff.mp (by omega : tl.length = 1)
        have hvalid := u.isAZeck; rw [hdtl, isAZeckWord_cons_iff] at hvalid
        simp only [isAZeckTail_cons, isAZeckTail_nil, and_true, Nat.zero_add] at hvalid
        have hd1_lt : d₁ < 2 := by
          rw [hdtl] at hlex; cases hlex with
          | rel hlt1 => exact hlt1
          | cons hrest => cases hrest with | rel _ => omega | cons _ => contradiction
        have hd1_eq : d₁ = 1 := by omega
        subst hd1_eq; exact ⟨d₀, Finset.mem_range.mpr hvalid.2.2, AZeckWord.ext hdtl.symm⟩
    · rintro (hlen1 | ⟨y, _, rfl⟩)
      · exact ⟨by change u.digits.length ≤ 2; omega,
          (AZeckWord.lt_iff u w).mpr (Or.inl (by change u.digits.length < 2; omega))⟩
      · exact ⟨le_rfl, (AZeckWord.lt_iff _ w).mpr (Or.inr ⟨rfl, List.Lex.rel (by omega)⟩)⟩
  have hdisj : Disjoint (wordFinsetLe a 1) img1 := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
    rw [mem_wordFinsetLe] at hu1
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, img1] at hu2
    obtain ⟨y, _, rfl⟩ := hu2; simp at hu1
  have himg_card : img1.card ≤ a.bigLambda 1 := by refine le_trans Finset.card_image_le ?_; simp
  have hbl1_lt : a.bigLambda 1 < a.totalLambda := by
    have hsum : a.bigLambda 1 + a.coeff a.order ≤ a.totalLambda := by
      rw [LinearRecSpec.totalLambda_def, LinearRecSpec.bigLambda_def, LinearRecSpec.bigLambda_def,
        Finset.Icc_self, Finset.sum_singleton]
      have hsub : ({1, a.order} : Finset ℕ) ⊆ Finset.Icc 1 a.order := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := a.coeff)
      rwa [Finset.sum_pair hord1.ne] at hle
    have := a.coeff_order_pos; omega
  have hrank_lt : aZeckRank a w + 1 < 2 * a.seq 1 := by
    have hcard_le : aZeckRank a w ≤ (a.seq 1 - 1) + a.bigLambda 1 := by
      rw [aZeckRank_def, hset, Finset.card_union_of_disjoint hdisj, card_wordFinsetLe]
      exact Nat.add_le_add_left himg_card _
    rw [a.seq_one_eq_totalLambda] at hcard_le ⊢; omega
  set N := aZeckRank a w + 1
  have hrep : aZeckRep a N = w := aZeckRep_eq_iff.mpr (by simp [N])
  have hev := hc.2.2 N (Nat.succ_pos _)
  rw [hrep] at hev
  have hval : evalPlaceVal c w.digits = 2 * a.seq 1 := by
    change evalPlaceVal c [2, 0] = 2 * a.seq 1; simp [hc_seq 1]
  omega

private theorem seq_eq_pow_of_order_one {a : LinearRecSpec} (h1 : a.order = 1) (n : ℕ) :
    a.seq n = a.totalLambda ^ n := by
  have htot : a.totalLambda = a.coeff 1 := by
    rw [LinearRecSpec.totalLambda_def, h1, LinearRecSpec.bigLambda_def, Finset.Icc_self,
      Finset.sum_singleton]
  induction n with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl, pow_zero]
  | succ n ih =>
    rw [a.seq_nat_rec (Nat.succ_pos n), h1, Finset.Icc_self, Finset.sum_singleton, ← htot]
    rw [show ((n + 1 : ℕ) : ℤ) - (1 : ℕ) = (n : ℤ) by omega, ih, pow_succ']

private theorem evalPlaceVal_lt_of_order_one {a : LinearRecSpec} (h1 : a.order = 1)
    {d : List ℕ} (hd : ∀ x ∈ d, x < a.totalLambda) :
    evalPlaceVal (fun i ↦ a.seq i) d < a.seq d.length := by
  induction d with
  | nil => simp [a.seq_le_zero le_rfl]
  | cons h t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hd
    rw [evalPlaceVal_cons, List.length_cons, seq_eq_pow_of_order_one h1 t.length,
      seq_eq_pow_of_order_one h1 (t.length + 1), pow_succ']
    have iht := ih hd.2; rw [seq_eq_pow_of_order_one h1 t.length] at iht
    have hmul : h * a.totalLambda ^ t.length + a.totalLambda ^ t.length =
        (h + 1) * a.totalLambda ^ t.length := by ring
    have hle : (h + 1) * a.totalLambda ^ t.length ≤ a.totalLambda * a.totalLambda ^ t.length :=
      Nat.mul_le_mul_right _ hd.1
    omega

private theorem evalPlaceVal_lex_lt_of_order_one {a : LinearRecSpec} (h1 : a.order = 1)
    {d₁ d₂ : List ℕ} (hlen : d₁.length = d₂.length)
    (hd₁ : ∀ x ∈ d₁, x < a.totalLambda) (hd₂ : ∀ x ∈ d₂, x < a.totalLambda)
    (hlex : List.Lex (· < ·) d₁ d₂) :
    evalPlaceVal (fun i ↦ a.seq i) d₁ < evalPlaceVal (fun i ↦ a.seq i) d₂ := by
  induction d₁ generalizing d₂ with
  | nil => cases d₂ with | nil => cases hlex | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases d₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.mem_cons, forall_eq_or_imp] at hd₁ hd₂
      rw [evalPlaceVal_cons, evalPlaceVal_cons, hlen]
      cases hlex with
      | rel hxy =>
        have hlt1 := evalPlaceVal_lt_of_order_one h1 hd₁.2; rw [hlen] at hlt1
        have hmul1 : x * a.seq ys.length + a.seq ys.length = (x + 1) * a.seq ys.length := by ring
        have hmul2 : (x + 1) * a.seq ys.length ≤ y * a.seq ys.length :=
          Nat.mul_le_mul_right _ hxy
        omega
      | cons hrest => have := ih hlen hd₁.2 hd₂.2 hrest; omega

private def IsGapValid (k : ℕ) (d : List ℕ) : Prop :=
  (∀ x ∈ d, x < 2) ∧ ∀ p < d.length, ∀ q < d.length, p < q →
    d[p]?.getD 0 ≠ 0 → d[q]?.getD 0 ≠ 0 → k ≤ q - p

private theorem isGapValid_tail {k h : ℕ} {t : List ℕ} (hht : IsGapValid k (h :: t)) :
    IsGapValid k t :=
  ⟨fun x hx ↦ hht.1 x (List.mem_cons_of_mem h hx), fun p hp q hq hpq hp0 hq0 ↦ by
    have := hht.2 (p + 1) (by simpa using hp) (q + 1) (by simpa using hq) (Nat.succ_lt_succ hpq)
      hp0 hq0
    omega⟩

private theorem isGapValid_drop {k : ℕ} {d : List ℕ} (hd : IsGapValid k d) (m : ℕ) :
    IsGapValid k (d.drop m) := by
  induction m generalizing d with
  | zero => simpa using hd
  | succ m ih =>
    cases d with
    | nil => simp only [List.drop_nil]; exact ⟨fun _ hx ↦ by simp at hx, fun _ h ↦ by simp at h⟩
    | cons h t => rw [List.drop_succ_cons]; exact ih (isGapValid_tail hd)

private theorem isGapValid_of_isAZeckWord {a : LinearRecSpec} (hk : 1 < a.order)
    (hlam : a.totalLambda = 2) {d : List ℕ} (hd : IsAZeckWord a d) :
    IsGapValid a.order d := by
  have hmu1 : a.mu 1 = a.order := by
    apply le_antisymm (a.mu_le_order 1)
    by_contra hlt
    have h1_lt : 1 < a.bigLambda (a.order - 1) :=
      lt_of_lt_of_le (a.lt_bigLambda_mu (by omega)) (a.bigLambda_mono (by omega))
    have hord : a.order - 1 + 1 = a.order := by omega
    have hbig : a.bigLambda (a.order - 1) + a.coeff a.order = a.totalLambda := by
      rw [LinearRecSpec.totalLambda_def, ← hord, a.bigLambda_succ, hord]
    have := a.coeff_order_pos; omega
  refine ⟨fun x hx ↦ hlam ▸ hd.lt_totalLambda hx, fun p hp q hq hpq hp0 hq0 ↦ ?_⟩
  have hq_eq1 : d[q]?.getD 0 = 1 := by
    have hq_mem : d[q]'hq ∈ d := List.getElem_mem hq
    have hlt := hlam ▸ hd.lt_totalLambda hq_mem
    simp only [List.getElem?_eq_getElem hq, Option.getD_some] at hq0 ⊢; omega
  have hcond := hd.2.2.2 q hq (by omega)
  rw [hq_eq1, hmu1] at hcond
  by_contra hlt_diff
  exact hp0 (hcond.2 p hpq (by omega))

private theorem seq_eq_add_of_two {a : LinearRecSpec} (hk : 1 < a.order)
    (hlam : a.totalLambda = 2) {n : ℕ} (hn : 1 ≤ n) :
    a.seq n = a.seq (n - 1 : ℕ) + a.seq ((n : ℤ) - a.order) := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 a.order := Finset.mem_Icc.mpr ⟨le_rfl, hk.le⟩
  have hk_mem : a.order ∈ (Finset.Icc 1 a.order).erase 1 :=
    Finset.mem_erase.mpr ⟨hk.ne', Finset.mem_Icc.mpr ⟨hk.le, le_rfl⟩⟩
  have hc_sum : a.coeff 1 + a.coeff a.order +
      ∑ i ∈ (Finset.Icc 1 a.order).erase 1 |>.erase a.order, a.coeff i = a.totalLambda := by
    rw [LinearRecSpec.totalLambda_def, LinearRecSpec.bigLambda_def,
      ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ hk_mem]; omega
  have hc1_pos := a.coeff_one_pos; have hck_pos := a.coeff_order_pos
  have hc1 : a.coeff 1 = 1 := by omega
  have hck : a.coeff a.order = 1 := by omega
  have hrest0 : ∀ i ∈ (Finset.Icc 1 a.order).erase 1 |>.erase a.order, a.coeff i = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  rw [a.seq_nat_rec hn, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ hk_mem]
  have hsum_zero : ∑ i ∈ (Finset.Icc 1 a.order).erase 1 |>.erase a.order,
      a.coeff i * a.seq ((n : ℤ) - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hrest0 i hi, zero_mul]
  rw [hsum_zero, hc1, hck, one_mul, one_mul, add_zero]
  rw [show ((n : ℤ) - (1 : ℕ)) = ((n - 1 : ℕ) : ℤ) by omega]

private theorem evalPlaceVal_lt_of_isGapValid {a : LinearRecSpec} (hk : 1 < a.order)
    (hlam : a.totalLambda = 2) :
    ∀ n : ℕ, ∀ d : List ℕ, d.length = n → IsGapValid a.order d →
      evalPlaceVal (fun i ↦ a.seq i) d < a.seq n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hlen hd; cases d with
    | nil => subst hlen; simp [a.seq_le_zero le_rfl]
    | cons h t =>
      simp only [List.length_cons] at hlen; subst hlen
      have ht_valid := isGapValid_tail hd
      have hh_lt : h < 2 := hd.1 h List.mem_cons_self
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [evalPlaceVal_cons, zero_mul, zero_add]
        exact lt_trans (ih t.length (Nat.lt_succ_self _) t rfl ht_valid)
          (a.seq_strictMono_nat (Nat.lt_succ_self _))
      · rw [evalPlaceVal_cons, one_mul]
        have ht_zero : ∀ j, (hj : j < t.length) → j < a.order - 1 → t[j] = 0 := by
          intro j hj hjo; by_contra hnz
          have hcond := hd.2 0 (by simp) (j + 1) (by simp only [List.length_cons]; omega)
            (Nat.succ_pos j) (by simp) (by simp [List.getElem?_eq_getElem hj, hnz])
          omega
        by_cases hshort : t.length < a.order - 1
        · have ht_all : t = List.replicate t.length 0 := List.ext_getElem (by simp)
            fun i hi _ ↦ by simp only [List.getElem_replicate]; exact ht_zero i hi (by omega)
          rw [ht_all, evalPlaceVal_replicate_zero, add_zero]
          exact a.seq_strictMono_nat (Nat.lt_succ_self _)
        · have hge : a.order - 1 ≤ t.length := Nat.le_of_not_lt hshort
          have htake : t.take (a.order - 1) = List.replicate (a.order - 1) 0 :=
            List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hge]) fun i hi1 hi2 ↦ by
              simp only [List.getElem_take, List.getElem_replicate]
              have hi_rep : i < a.order - 1 := by simpa [List.length_replicate] using hi2
              exact ht_zero i (by omega) hi_rep
          have ht_split : t = List.replicate (a.order - 1) 0 ++ t.drop (a.order - 1) := by
            rw [← htake, List.take_append_drop]
          have ih_drop := ih (t.length + 1 - a.order) (by omega) (t.drop (a.order - 1))
            (by rw [List.length_drop]; omega) (isGapValid_drop ht_valid (a.order - 1))
          have hev_t : evalPlaceVal (fun i ↦ a.seq i) t =
              evalPlaceVal (fun i ↦ a.seq i) (t.drop (a.order - 1)) := by
            conv_lhs => rw [ht_split]
            exact evalPlaceVal_replicate_zero_append _ _ _
          have hrec := seq_eq_add_of_two hk hlam (by omega : 1 ≤ t.length + 1)
          have hcast2 : ((t.length + 1 : ℕ) : ℤ) - a.order =
              ((t.length + 1 - a.order : ℕ) : ℤ) := by omega
          rw [Nat.add_sub_cancel, hcast2] at hrec; rw [hev_t, hrec]; omega

private theorem evalPlaceVal_lex_lt_of_isGapValid {a : LinearRecSpec} (hk : 1 < a.order)
    (hlam : a.totalLambda = 2) {d₁ d₂ : List ℕ} (hlen : d₁.length = d₂.length)
    (hd₁ : IsGapValid a.order d₁) (hd₂ : IsGapValid a.order d₂)
    (hlex : List.Lex (· < ·) d₁ d₂) :
    evalPlaceVal (fun i ↦ a.seq i) d₁ < evalPlaceVal (fun i ↦ a.seq i) d₂ := by
  induction d₁ generalizing d₂ with
  | nil => cases d₂ with | nil => cases hlex | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases d₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxs := isGapValid_tail hd₁; have hys := isGapValid_tail hd₂
      rw [evalPlaceVal_cons, evalPlaceVal_cons, hlen]
      cases hlex with
      | rel hxy =>
        have hx2 := hd₁.1 x List.mem_cons_self; have hy2 := hd₂.1 y List.mem_cons_self
        have hx0 : x = 0 := by omega
        have hy1 : y = 1 := by omega
        subst hx0 hy1
        have hlt := evalPlaceVal_lt_of_isGapValid hk hlam xs.length xs rfl hxs
        rw [hlen] at hlt; simp only [zero_mul, zero_add, one_mul]; omega
      | cons hrest => have := ih hlen hxs hys hrest; omega

private theorem evalPlaceVal_seq_strictMono_of_case {a : LinearRecSpec}
    (hcase : a.order = 1 ∨ (1 < a.order ∧ a.totalLambda = 2)) :
    StrictMono (fun w : AZeckWord a ↦ evalPlaceVal (fun i ↦ a.seq i) w.digits) := by
  intro w₁ w₂ hw
  have h1_le_tail : ∀ w : AZeckWord a, a.seq ((w.digits.length - 1 : ℕ) : ℤ) ≤
      evalPlaceVal (fun i ↦ a.seq i) w.digits := by
    intro w; obtain ⟨hd, tl, hdtl⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
    have hpos : 1 ≤ hd := by
      have := w.isAZeck.head_pos; simp only [hdtl, List.getElem_cons_zero] at this; exact this
    rw [hdtl, evalPlaceVal_cons]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hmul : a.seq tl.length ≤ hd * a.seq tl.length := Nat.le_mul_of_pos_left _ hpos; omega
  have h1len := w₁.isAZeck.length_pos
  rcases hcase with h1 | ⟨hk, hlam⟩
  · rcases (AZeckWord.lt_iff w₁ w₂).mp hw with hlen_lt | ⟨hlen_eq, hlex⟩
    · have hlt1 := evalPlaceVal_lt_of_order_one h1 w₁.isAZeck.2.1
      have hle_seq : a.seq w₁.digits.length ≤ a.seq ((w₂.digits.length - 1 : ℕ) : ℤ) :=
        a.seq_strictMono_nat.monotone (by omega : w₁.digits.length ≤ w₂.digits.length - 1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle_seq) (h1_le_tail w₂)
    · exact evalPlaceVal_lex_lt_of_order_one h1 hlen_eq w₁.isAZeck.2.1 w₂.isAZeck.2.1 hlex
  · have hg1 := isGapValid_of_isAZeckWord hk hlam w₁.isAZeck
    have hg2 := isGapValid_of_isAZeckWord hk hlam w₂.isAZeck
    rcases (AZeckWord.lt_iff w₁ w₂).mp hw with hlen_lt | ⟨hlen_eq, hlex⟩
    · have hlt1 := evalPlaceVal_lt_of_isGapValid hk hlam w₁.digits.length w₁.digits rfl hg1
      have hle_seq : a.seq w₁.digits.length ≤ a.seq ((w₂.digits.length - 1 : ℕ) : ℤ) :=
        a.seq_strictMono_nat.monotone (by omega : w₁.digits.length ≤ w₂.digits.length - 1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle_seq) (h1_le_tail w₂)
    · exact evalPlaceVal_lex_lt_of_isGapValid hk hlam hlen_eq hg1 hg2 hlex

private theorem one_le_evalPlaceVal_seq (a : LinearRecSpec) (w : AZeckWord a) :
    1 ≤ evalPlaceVal (fun i ↦ a.seq i) w.digits := by
  obtain ⟨hd, tl, hdtl⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
  have hpos : 1 ≤ hd := by
    have := w.isAZeck.head_pos; simp only [hdtl, List.getElem_cons_zero] at this; exact this
  rw [hdtl, evalPlaceVal_cons]
  have hmul : 1 ≤ hd * a.seq tl.length := Nat.mul_pos hpos (a.one_le_seq tl.length); omega

/-- **Proposition :** the `a`-Zeckendorf representation system is a place
value system if and only if `a.order = 1` or (`1 < a.order ∧ a.totalLambda = 2`). -/
theorem isPlaceValueRep_iff (a : LinearRecSpec) :
    IsPlaceValueRep a ↔ a.order = 1 ∨ (1 < a.order ∧ a.totalLambda = 2) := by
  refine ⟨isPlaceValueRep_imp_case, fun hcase ↦ ⟨fun i ↦ a.seq i, a.seq_strictMono_nat,
      a.seq_le_zero le_rfl, fun N hN ↦ ?_⟩⟩
  let ev : AZeckWord a → ℕ := fun w ↦ evalPlaceVal (fun i ↦ a.seq i) w.digits
  have hev_strict : StrictMono ev := evalPlaceVal_seq_strictMono_of_case hcase
  have hev_lt : ∀ w : AZeckWord a, ev w < a.seq w.digits.length := fun w ↦ by
    rcases hcase with h1 | ⟨hk, hlam⟩
    · exact evalPlaceVal_lt_of_order_one h1 w.isAZeck.2.1
    · exact evalPlaceVal_lt_of_isGapValid hk hlam w.digits.length w.digits rfl
        (isGapValid_of_isAZeckWord hk hlam w.isAZeck)
  have hev_img : ∀ t : ℕ, (wordFinsetLe a t).image ev = Finset.Ico 1 (a.seq t) := by
    intro t; refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Ico.mpr ⟨one_le_evalPlaceVal_seq a w,
        lt_of_lt_of_le (hev_lt w) (a.seq_strictMono_nat.monotone (mem_wordFinsetLe.mp hw))⟩
    · rw [Finset.card_image_of_injective _ hev_strict.injective, card_wordFinsetLe, Nat.card_Ico]
  have hrank_ev : ∀ w : AZeckWord a, aZeckRank a w = ev w - 1 := by
    intro w; set t := w.digits.length
    have hfilt : (wordFinsetLe a t).filter (· < w) =
        (wordFinsetLe a t).filter (fun u ↦ ev u < ev w) := by
      ext u; simp only [Finset.mem_filter, hev_strict.lt_iff_lt]
    have himg_filt : ((wordFinsetLe a t).filter (fun u ↦ ev u < ev w)).image ev =
        Finset.Ico 1 (ev w) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨u, ⟨_, hu2⟩, rfl⟩; exact ⟨one_le_evalPlaceVal_seq a u, hu2⟩
      · rintro ⟨hm1, hmw⟩
        have hm_mem : m ∈ (wordFinsetLe a t).image ev := by
          rw [hev_img t, Finset.mem_Ico]; exact ⟨hm1, lt_trans hmw (hev_lt w)⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm_mem
        exact ⟨u, ⟨hu, hmw⟩, rfl⟩
    rw [aZeckRank_def, hfilt, ← Finset.card_image_of_injective _ hev_strict.injective,
      himg_filt, Nat.card_Ico]
  have hev_rank := hrank_ev (aZeckRep a N)
  rw [aZeckRank_aZeckRep a N] at hev_rank
  have h1 := one_le_evalPlaceVal_seq a (aZeckRep a N)
  have hN1 : 1 ≤ N := hN
  dsimp only [ev] at hev_rank; omega

/-- Concrete witness: the Conolly recurrence `[2]` (`k = 1`) yields a place-value system. -/
theorem isPlaceValueRep_conolly : IsPlaceValueRep LinearRecSpec.conolly :=
  (isPlaceValueRep_iff LinearRecSpec.conolly).mpr (Or.inl rfl)

/-- Concrete witness: the Fibonacci recurrence `[1, 1]` (`k > 1, Λ = 2`) yields a place-value
system. -/
theorem isPlaceValueRep_fib : IsPlaceValueRep LinearRecSpec.fib :=
  (isPlaceValueRep_iff LinearRecSpec.fib).mpr (Or.inr ⟨by decide, by decide⟩)

/-- Concrete non-example: `[1, 2, 0, 3]` (`k = 4, Λ = 6`) does not yield a place-value
system. -/
theorem not_isPlaceValueRep_ex1203 : ¬ IsPlaceValueRep LinearRecSpec.ex1203 := by
  rw [isPlaceValueRep_iff]
  decide

end PlaceValue

end Papers.arxiv_2203_09340
