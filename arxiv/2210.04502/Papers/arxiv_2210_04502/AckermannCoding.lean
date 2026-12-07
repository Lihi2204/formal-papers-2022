module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Reunion of Gödel,
   Tarski, Carnap, and Rosser", arXiv:2210.04502 (v2), https://arxiv.org/abs/2210.04502.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_04502.Coding

import Mathlib.Algebra.BigOperators.Fin

/-!
# Ackermann's (1937) Prefix String Coding on $\mathcal{L}^*$

Constructs Ackermann's (1937) computable injective coding `ackermannCode` on finite syntactic
expressions `List (SyntaxSym LStar)` from Definitions  and Lemma
 of Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap, and Rosser*
(`arXiv:2210.04502v2`), establishes its explicit iterated-exponent sum representation, odd symbol
encoding ($\neg \mapsto 3$), injectivity, computability, non-surjectivity (neither $0$ nor $4$ is
in the range), the negation shift $\llceil \neg \eta \rrceil = 16(1 + \llceil \eta \rrceil)$ for
nonempty $\eta$, and the counterexample at the empty string $\eta = []$ ($16 \ne 32$).

## Main declarations

- `Papers.arxiv_2210_04502.ackermannSymCode`: injective primitive-recursive odd coding of
  `SyntaxSym LStar` with `.neg ↦ 3`.
- `Papers.arxiv_2210_04502.ackermannRaw`, `ackermannRaw_eq_sum`, `ackermannRaw_injective`:
  Ackermann's Horner-form code on `List ℕ`, proved equal to
  $\sum_{k=1}^\ell 2^{\sum_{j=1}^k (a_j + 1)}$ and injective on all `List ℕ`.
- `Papers.arxiv_2210_04502.ackermannCode`, `ackermannCode_eq_sum`, `ackermannCode_ne_zero`,
  `ackermannCode_ne_four`, `ackermannCode_injective`, `computable_ackermannCode`,
  `ackermannCoding`: full `GodelCoding LStar` instance via Ackermann coding.
- `Papers.arxiv_2210_04502.ackermannCode_neg_cons`,
  `Papers.arxiv_2210_04502.ackermannCode_neg_singleton_ne`: nonempty negation-shift law
   and empty-string erratum witness.

## Source correspondence (`main.tex`)

- : `ackermannSymCode`, `ackermannRaw`, `ackermannRaw_eq_sum`,
  `ackermannCode`, `ackermannCode_eq_sum`, `ackermannCode_ne_zero`, `ackermannCode_ne_four`,
  `ackermannCode_injective`, `computable_ackermannCode`, `ackermannCoding`.
- : `ackermannCode_neg_cons`, `ackermannCode_neg_singleton_ne`.

## Formalization Notes

-  states $\llceil \neg\eta \rrceil = 16(1 + \llceil\eta\rrceil)$ for every
  string $\eta$; for $\eta = []$ (coded as $1$ in ), the left-hand side is
  $2^{3+1} = 16$ while the right-hand side is $16(1 + 1) = 32$ (`ackermannCode_neg_singleton_ne`).
  The identity holds for every nonempty string $\eta \ne []$ (`ackermannCode_neg_cons`).
-/

@[expose] public section

namespace Papers.arxiv_2210_04502

open FirstOrder

attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt
/-! ### 1. Odd Symbol Coding on `SyntaxSym LStar` -/

section SymbolCode

/-- Odd symbol code on `SyntaxSym LStar`, assigning `3` to `.neg` and `2 * encode s + 5` to all
other symbols. -/
def ackermannSymCode (s : SyntaxSym LStar) : ℕ :=
  if s = .neg then 3 else 2 * Encodable.encode s + 5

/-- Definitional equation unfolding `ackermannSymCode`. -/
theorem ackermannSymCode_def (s : SyntaxSym LStar) :
    ackermannSymCode s = if s = .neg then 3 else 2 * Encodable.encode s + 5 := rfl

@[simp, grind =]
theorem ackermannSymCode_neg : ackermannSymCode .neg = 3 := rfl

/-- For every non-negation symbol `s`, `ackermannSymCode s = 2 * Encodable.encode s + 5`. -/
@[simp, grind =]
theorem ackermannSymCode_of_ne_neg {s : SyntaxSym LStar} (hs : s ≠ .neg) :
    ackermannSymCode s = 2 * Encodable.encode s + 5 := by simp [ackermannSymCode, hs]

/-- Every syntactic symbol is assigned an odd natural number by `ackermannSymCode`. -/
theorem ackermannSymCode_mod_two (s : SyntaxSym LStar) : ackermannSymCode s % 2 = 1 := by
  by_cases hs : s = .neg
  · subst hs; rfl
  · rw [ackermannSymCode_of_ne_neg hs]; omega

/-- Every symbol code satisfies `3 ≤ ackermannSymCode s`. -/
theorem three_le_ackermannSymCode (s : SyntaxSym LStar) : 3 ≤ ackermannSymCode s := by
  by_cases hs : s = .neg
  · subst hs; exact le_rfl
  · rw [ackermannSymCode_of_ne_neg hs]; omega

/-- `ackermannSymCode` is injective on `SyntaxSym LStar`. -/
theorem ackermannSymCode_injective : Function.Injective ackermannSymCode := by
  intro s₁ s₂ h
  by_cases h₁ : s₁ = .neg <;> by_cases h₂ : s₂ = .neg
  · exact h₁.trans h₂.symm
  · rw [h₁, ackermannSymCode_neg, ackermannSymCode_of_ne_neg h₂] at h; omega
  · rw [ackermannSymCode_of_ne_neg h₁, h₂, ackermannSymCode_neg] at h; omega
  · rw [ackermannSymCode_of_ne_neg h₁, ackermannSymCode_of_ne_neg h₂] at h
    exact Encodable.encode_injective (by omega)

/-- `ackermannSymCode` is primitive recursive on `SyntaxSym LStar`. -/
theorem primrec_ackermannSymCode : Primrec ackermannSymCode :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (SyntaxSym.neg : SyntaxSym LStar)))
    (Primrec.const 3)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
      (Primrec.const 5))

end SymbolCode

/-! ### 2. Ackermann Sum on Symbol-Code Lists -/

section AckermannRaw

/-- Raw Horner-form Ackermann code of a finite list of natural numbers: `[] ↦ 0` and
`a :: l ↦ 2 ^ (a + 1) * (1 + ackermannRaw l)`. -/
def ackermannRaw : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ (a + 1) * (1 + ackermannRaw l)

@[simp, grind =]
theorem ackermannRaw_nil : ackermannRaw [] = 0 := rfl

@[simp, grind =]
theorem ackermannRaw_cons (a : ℕ) (l : List ℕ) :
    ackermannRaw (a :: l) = 2 ^ (a + 1) * (1 + ackermannRaw l) := rfl

/-- `ackermannRaw l` is always even. -/
theorem ackermannRaw_mod_two (l : List ℕ) : ackermannRaw l % 2 = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [ackermannRaw_cons, pow_succ', mul_assoc]
    exact Nat.mul_mod_right 2 _

private lemma ackermannRaw_odd_succ_mod_two (l : List ℕ) : (1 + ackermannRaw l) % 2 = 1 := by
  have hev := ackermannRaw_mod_two l; omega

private lemma pow_two_mul_odd_inj {a₁ a₂ m₁ m₂ : ℕ} (hm₁ : m₁ % 2 = 1) (hm₂ : m₂ % 2 = 1)
    (h : 2 ^ (a₁ + 1) * m₁ = 2 ^ (a₂ + 1) * m₂) : a₁ = a₂ ∧ m₁ = m₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have hpow : 2 ^ (a₂ + 1) = 2 ^ (a₁ + 1) * 2 ^ (d + 1) := by
        rw [hd, show a₁ + d + 1 + 1 = (a₁ + 1) + (d + 1) by omega, pow_add]
      rw [hpow, mul_assoc] at h
      have h' := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (a₁ + 1)) h
      have hev : (2 ^ (d + 1) * m₂) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [← h'] at hev; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow : 2 ^ (a₁ + 1) = 2 ^ (a₂ + 1) * 2 ^ (d + 1) := by
        rw [hd, show a₂ + d + 1 + 1 = (a₂ + 1) + (d + 1) by omega, pow_add]
      rw [hpow, mul_assoc] at h
      have h' := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (a₂ + 1)) h.symm
      have hev : (2 ^ (d + 1) * m₁) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [← h'] at hev; omega
  subst ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (a₁ + 1)) h⟩

/-- `ackermannRaw` is injective on all `List ℕ`. -/
theorem ackermannRaw_injective : Function.Injective ackermannRaw := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons a l =>
      rw [ackermannRaw_nil, ackermannRaw_cons] at h
      have hpos : 0 < 2 ^ (a + 1) * (1 + ackermannRaw l) :=
        Nat.mul_pos (pow_pos (by omega : 0 < 2) _) (by omega)
      omega
  | cons a₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      rw [ackermannRaw_nil, ackermannRaw_cons] at h
      have hpos : 0 < 2 ^ (a₁ + 1) * (1 + ackermannRaw t₁) :=
        Nat.mul_pos (pow_pos (by omega : 0 < 2) _) (by omega)
      omega
    | cons a₂ t₂ =>
      rw [ackermannRaw_cons, ackermannRaw_cons] at h
      obtain ⟨rfl, hm⟩ := pow_two_mul_odd_inj (ackermannRaw_odd_succ_mod_two t₁)
        (ackermannRaw_odd_succ_mod_two t₂) h
      have ht : t₁ = t₂ := ih (by omega)
      rw [ht]

/-- Explicit double-sum identity $\mathrm{ackermannRaw}\ \langle a_1, \dots, a_\ell \rangle =
\sum_{k=1}^\ell 2^{\sum_{j=1}^k (a_j + 1)}$. -/
theorem ackermannRaw_eq_sum (l : List ℕ) :
    ackermannRaw l =
      ∑ k : Fin l.length,
        2 ^ (∑ j ∈ Finset.univ.filter (· ≤ k), (l[j] + 1)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [ackermannRaw_cons, ih, mul_add, mul_one, Finset.mul_sum]
    have hcons :
        (∑ k : Fin (a :: t).length,
          2 ^ (∑ j ∈ Finset.univ.filter (· ≤ k), ((a :: t)[j] + 1))) =
        ∑ k : Fin (t.length + 1),
          2 ^ (∑ j ∈ Finset.univ.filter (· ≤ k), ((a :: t)[j.val] + 1)) := by
      simp only [Fin.getElem_fin]; rfl
    rw [hcons, Fin.sum_univ_succ]
    congr 1
    · have hf0 : Finset.univ.filter (· ≤ (0 : Fin (t.length + 1))) = {0} := by
        ext j; simp
      rw [hf0]; simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_add]; congr 1
      have hsum :
          (∑ j : Fin (t.length + 1), if j ≤ k.succ then (a :: t)[j.val] + 1 else 0) =
            (a + 1) + ∑ j : Fin t.length, if j ≤ k then t[j] + 1 else 0 := by
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_le_succ_iff]
      simpa only [Finset.sum_filter] using hsum.symm

private lemma ackermannRaw_eq_foldr (l : List ℕ) :
    ackermannRaw l = l.foldr (fun a acc ↦ 2 ^ (a + 1) * (1 + acc)) 0 := by
  induction l with | nil => rfl | cons a t ih => simp [ackermannRaw_cons, ih]

private lemma primrec_pow_two : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
  change Nat.rec 1 (fun _ IH ↦ IH * 2) n = 2 ^ n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

/-- `ackermannRaw` is primitive recursive on `List ℕ`. -/
theorem primrec_ackermannRaw : Primrec ackermannRaw := by
  have hstep : Primrec fun q : List ℕ × (ℕ × ℕ) ↦ 2 ^ (q.2.1 + 1) * (1 + q.2.2) :=
    Primrec.nat_mul.comp
      (primrec_pow_two.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).of_eq
    fun l ↦ (ackermannRaw_eq_foldr l).symm

end AckermannRaw

/-! ### 3. Ackermann's Coding on `List (SyntaxSym LStar)` and Negation Shift -/

section AckermannCoding

/-- Ackermann's (1937) coding $\llceil \eta \rrceil$ on syntactic symbol strings over
$\mathcal{L}^*$: sends the empty string `[]` to `1`, and every nonempty string `η` to
`ackermannRaw (η.map ackermannSymCode)`. -/
def ackermannCode (η : List (SyntaxSym LStar)) : ℕ :=
  if η = [] then 1 else ackermannRaw (η.map ackermannSymCode)

/-- Definitional equation unfolding `ackermannCode`. -/
theorem ackermannCode_def (η : List (SyntaxSym LStar)) :
    ackermannCode η = if η = [] then 1 else ackermannRaw (η.map ackermannSymCode) := rfl

@[simp, grind =]
theorem ackermannCode_nil : ackermannCode [] = 1 := rfl

/-- Evaluation of `ackermannCode` on a nonempty string `s :: η`. -/
theorem ackermannCode_cons (s : SyntaxSym LStar) (η : List (SyntaxSym LStar)) :
    ackermannCode (s :: η) =
      2 ^ (ackermannSymCode s + 1) * (1 + ackermannRaw (η.map ackermannSymCode)) := by
  simp [ackermannCode, ackermannRaw_cons]

/-- Whenever `η ≠ []`, `ackermannCode η` equals `ackermannRaw (η.map ackermannSymCode)`. -/
theorem ackermannCode_of_ne_nil {η : List (SyntaxSym LStar)} (hη : η ≠ []) :
    ackermannCode η = ackermannRaw (η.map ackermannSymCode) := by simp [ackermannCode, hη]

/-- Explicit iterated-exponent sum formula for `ackermannCode` on nonempty strings. -/
theorem ackermannCode_eq_sum {η : List (SyntaxSym LStar)} (hη : η ≠ []) :
    ackermannCode η =
      ∑ k : Fin η.length,
        2 ^ (∑ j ∈ Finset.univ.filter (· ≤ k), (ackermannSymCode η[j] + 1)) := by
  rw [ackermannCode_of_ne_nil hη, ackermannRaw_eq_sum]
  refine Fintype.sum_equiv (finCongr (List.length_map ackermannSymCode)) _ _ fun k ↦ ?_
  congr 1; simp only [Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr (List.length_map ackermannSymCode)) _ _ fun j ↦ ?_
  have hle : j ≤ k ↔
      finCongr (List.length_map ackermannSymCode) j ≤
        finCongr (List.length_map ackermannSymCode) k := Iff.rfl
  simp only [hle, Fin.getElem_fin, List.getElem_map]; rfl

/-- `16` divides `ackermannCode η` for every nonempty string `η`. -/
theorem sixteen_dvd_ackermannCode_of_ne_nil {η : List (SyntaxSym LStar)} (hη : η ≠ []) :
    16 ∣ ackermannCode η := by
  cases η with
  | nil => exact absurd rfl hη
  | cons s t =>
    rw [ackermannCode_cons]
    have hge : 4 ≤ ackermannSymCode s + 1 := Nat.succ_le_succ (three_le_ackermannSymCode s)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num, mul_assoc]
    exact dvd_mul_right 16 _

/-- `0` is never the Ackermann code of any string. -/
theorem ackermannCode_ne_zero (η : List (SyntaxSym LStar)) : ackermannCode η ≠ 0 := by
  cases η with
  | nil => simp
  | cons s t =>
    rw [ackermannCode_cons]
    exact Nat.ne_of_gt (Nat.mul_pos (pow_pos (by omega : 0 < 2) _) (by omega))

/-- `4` is never the Ackermann code of any string, proving non-surjectivity.
-/
theorem ackermannCode_ne_four (η : List (SyntaxSym LStar)) : ackermannCode η ≠ 4 := by
  cases η with
  | nil => simp
  | cons s t =>
    have hpos : 0 < ackermannCode (s :: t) := Nat.pos_of_ne_zero (ackermannCode_ne_zero _)
    have hdvd : 16 ∣ ackermannCode (s :: t) :=
      sixteen_dvd_ackermannCode_of_ne_nil (List.cons_ne_nil s t)
    have hge : 16 ≤ ackermannCode (s :: t) := Nat.le_of_dvd hpos hdvd
    omega

/-- `ackermannCode` is injective on `List (SyntaxSym LStar)`. -/
theorem ackermannCode_injective : Function.Injective ackermannCode := by
  intro η₁ η₂ h
  by_cases h₁ : η₁ = [] <;> by_cases h₂ : η₂ = []
  · exact h₁.trans h₂.symm
  · subst h₁
    rw [ackermannCode_nil] at h
    have hdvd : 16 ∣ ackermannCode η₂ := sixteen_dvd_ackermannCode_of_ne_nil h₂
    rw [← h] at hdvd; norm_num at hdvd
  · subst h₂
    rw [ackermannCode_nil] at h
    have hdvd : 16 ∣ ackermannCode η₁ := sixteen_dvd_ackermannCode_of_ne_nil h₁
    rw [h] at hdvd; norm_num at hdvd
  · rw [ackermannCode_of_ne_nil h₁, ackermannCode_of_ne_nil h₂] at h
    exact List.map_injective_iff.mpr ackermannSymCode_injective (ackermannRaw_injective h)

/-- `ackermannCode` is primitive recursive. -/
theorem primrec_ackermannCode : Primrec ackermannCode :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [])) (Primrec.const 1)
    (primrec_ackermannRaw.comp
      (Primrec.list_map Primrec.id (primrec_ackermannSymCode.comp Primrec.snd).to₂))

/-- `ackermannCode` is computable. -/
theorem computable_ackermannCode : Computable ackermannCode := primrec_ackermannCode.to_comp

/-- Ackermann's (1937) coding bundled as a `GodelCoding LStar`. -/
def ackermannCoding : GodelCoding LStar where
  toNat := ackermannCode
  toNat_injective := ackermannCode_injective
  computable_toNat := computable_ackermannCode

/-- **Code of Negation (, nonempty strings)**: for every nonempty string
$\eta \ne []$, $\llceil \neg \eta \rrceil = 16(1 + \llceil \eta \rrceil)$. -/
theorem ackermannCode_neg_cons {η : List (SyntaxSym LStar)} (hη : η ≠ []) :
    ackermannCode (.neg :: η) = 16 * (1 + ackermannCode η) := by
  rw [ackermannCode_cons, ackermannSymCode_neg, ackermannCode_of_ne_nil hη]
  norm_num

/-- **Empty-string counterexample to **: for the empty string `η = []`
(`ackermannCode [] = 1`), `ackermannCode [.neg] = 16` whereas `16 * (1 + ackermannCode []) = 32`. -/
theorem ackermannCode_neg_singleton_ne :
    ackermannCode [.neg] = 16 ∧ 16 * (1 + ackermannCode []) = 32 ∧
      ackermannCode [.neg] ≠ 16 * (1 + ackermannCode []) := by
  norm_num [ackermannCode_cons, ackermannSymCode_neg]

end AckermannCoding

end Papers.arxiv_2210_04502
