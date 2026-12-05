module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Extremal sequences related to the Jacobi symbol", arXiv:2201.00127,
   https://arxiv.org/abs/2201.00127. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.WeightedZeroSum.UnitExtremal
public import Papers.arxiv_2201_00127.JacobiWeights

import PaperLib.Combinatorics.Additive.WeightedZeroSum.QuadResidues

/-!
# Zero-Sum Constants and Extremal Sequences for $S(n)$ over $\mathbb{Z}/n\mathbb{Z}$

Zero-sum criteria, weighted constants $D_{S(n)}(n)$ and $C_{S(n)}(n)$, and characterizations of
$D$-extremal and $C$-extremal sequences for $S(n) = \{x \in U(n) : (x / n) = 1\}$ over
$\mathbb{Z}/n\mathbb{Z}$ following Mondal, Paul, and Paul (`arXiv:2201.00127`).

## Main declarations

* `squarefree_odd_of_forall_prime_dvd_ge_seven`, `squarefree_cardFactors_eq_one_iff_prime`,
  `val_coprime_prime_iff_castHom_ne_zero`, `val_coprime_prime_iff_not_dvd`,
  `isCoprime_natCast_prime_iff_not_dvd`,
  `isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit`,
  `isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit_of_one_lt`,
  `isWeightedZeroSumSeq_jacobiOneSet_of_exists_prime_ge_seven`,
  `isWeightedZeroSumSeq_jacobiOneSet_of_three_coprime`,
  `weightedDavenportConst_jacobiOneSet_prime`,
  `weightedConsecZeroSumConst_jacobiOneSet_prime`,
  `weightedDavenportConst_jacobiOneSet`, `weightedConsecZeroSumConst_jacobiOneSet`,
  `not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff`,
  `not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff_opposite`,
  `hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff`,
  `hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff_opposite`,
  `isDExtremalSeq_unitSet_of_jacobiOneSet`,
  `isDExtremalSeq_jacobiOneSet_of_cardFactors_eq_two`,
  `isDExtremalSeq_jacobiOneSet_iff_unitSet`,
  `isDExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne`,
  `isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two`,
  `isDExtremalSeq_jacobiOneSet_iff_perm_of_cardFactors_eq_two_of_mod_four_eq_one`,
  `isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two_of_mod_four_eq_three`,
  `isDExtremalSeq_jacobiOneSet_ninetyOne_counterexample`,
  `isDExtremalSeq_jacobiOneSet_prime_iff_opposite`,
  `isCExtremalSeq_jacobiOneSet_prime_iff_opposite`,
  `isDExtremalSeq_jacobiOneSet_seven_counterexample`,
  `isCExtremalSeq_jacobiOneSet_iff_unitSet`,
  `isCExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne_one`.

## Source correspondence

Sections 1–4 of `main.tex` (`arXiv:2201.00127`):
 (`isCExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne_one`,
`isDExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne`); Lemmas 2.5–2.6; Theorem 2.7;
Theorems 3.1–3.2;
Remarks 3.3 & 4.2; Theorem 4.1.

## Formalization Notes

* **Theorems 3.1–3.2 at $\Omega(n) = 2$**: For
  $n \equiv 3 \pmod 4$, $-1 \in U(n) \setminus S(n)$, so a pair in $U(n) \setminus S(n)$ is
  $D$-extremal for $S(n)$ with no entry in $S(n)$; witnessed by $[-1, -1]$ at $n = 91$
  (`isDExtremalSeq_jacobiOneSet_ninetyOne_counterexample`).
* **Remarks 3.3 & 4.2 ($p \equiv 3 \pmod 4$)**: The prime permutation form likewise requires
  $p \equiv 1 \pmod 4$; witnessed by $[3, 3]$ at $p = 7$
  (`isDExtremalSeq_jacobiOneSet_seven_counterexample`).
-/

public section

namespace Papers.arxiv_2201_00127

open ZMod AddCommMonoid
open scoped List

/-! ### 1. Arithmetic and prime-coprimality bridges -/

/-- Any squarefree natural number whose prime divisors are all at least $7$ is odd. -/
theorem squarefree_odd_of_forall_prime_dvd_ge_seven {n : ℕ} (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) : Odd n := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) with rfl | _
  · exact odd_one
  · exact Nat.odd_iff.mpr (by
      by_contra hmod
      have := h7 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero (by omega)); omega)

/-- A squarefree natural number $n$ satisfies $\Omega(n) = 1$ if and only if $n$ is prime. -/
theorem squarefree_cardFactors_eq_one_iff_prime {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = 1 ↔ n.Prime := by
  rw [hsq.cardFactors_eq_card_primeFactors]
  refine ⟨fun hcard ↦ ?_, fun hp ↦ by rw [hp.primeFactors, Finset.card_singleton]⟩
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
  have hprod : ∏ q ∈ n.primeFactors, q = n := by
    calc ∏ q ∈ n.primeFactors, q
        = ∏ q ∈ n.primeFactors, q ^ n.factorization q := Finset.prod_congr rfl fun q hq ↦ by
          rw [Nat.factorization_eq_one_of_squarefree hsq
            (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq), pow_one]
      _ = n := (Nat.prod_primeFactors_pow_factorization hsq.ne_zero).symm
  rw [hp_eq, Finset.prod_singleton] at hprod
  exact hprod ▸ Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)


/-- For $n \ne 0$ and a prime divisor $p \mid n$, `x.val` is coprime to $p$ if and only if the
canonical projection of $x$ modulo $p$ is nonzero. -/
theorem val_coprime_prime_iff_castHom_ne_zero {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hdvd : p ∣ n) (x : ZMod n) :
    x.val.Coprime p ↔ ZMod.castHom hdvd (ZMod p) x ≠ 0 := by
  have hcast : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val
  rw [hcast, ne_eq, ZMod.natCast_eq_zero_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- For $n \ne 0$ and a prime divisor $p \mid n$, `x.val` is coprime to $p$ if and only if
$(p : \mathbb{Z}/n\mathbb{Z})$ does not divide $x$. -/
theorem val_coprime_prime_iff_not_dvd {n p : ℕ} [NeZero n] (hp : p.Prime) (hdvd : p ∣ n)
    (x : ZMod n) :
    x.val.Coprime p ↔ ¬ ((p : ZMod n) ∣ x) := by
  rw [val_coprime_prime_iff_castHom_ne_zero hp hdvd x, ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x]

/-- For $n \ne 0$ and a prime divisor $p \mid n$, `(p : ZMod n)` and $x$ are coprime in
$\mathbb{Z}/n\mathbb{Z}$ if and only if `(p : ZMod n)` does not divide $x$. -/
theorem isCoprime_natCast_prime_iff_not_dvd {n p : ℕ} [NeZero n] (hp : p.Prime) (hdvd : p ∣ n)
    (x : ZMod n) :
    IsCoprime (p : ZMod n) x ↔ ¬ ((p : ZMod n) ∣ x) := by
  refine ⟨fun ⟨a, b, hab⟩ ⟨k, hk⟩ ↦ ?_, fun hndvd ↦ ?_⟩
  · have hunit : IsUnit (p : ZMod n) :=
      isUnit_iff_exists_inv.mpr ⟨a + b * k, by rw [hk] at hab; linear_combination hab⟩
    have h0unit : IsUnit (0 : ZMod p) := by
      have hc : ZMod.castHom hdvd (ZMod p) (p : ZMod n) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      exact hc ▸ hunit.map (ZMod.castHom hdvd (ZMod p))
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one (isUnit_zero_iff.mp h0unit)
  · simpa only [map_natCast, ZMod.natCast_zmod_val] using IsCoprime.map
      (Nat.Coprime.isCoprime ((val_coprime_prime_iff_not_dvd hp hdvd x).mpr hndvd).symm)
      (Int.castRingHom (ZMod n))

/-! ### Private CRT and squarefree arithmetic helpers -/

private lemma coprime_div_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hdvd : d ∣ n) :
    d.Coprime (n / d) :=
  (Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hdvd).symm ▸ hsq)).symm

private lemma not_isSquare_of_squarefree_of_one_lt {n : ℕ} (hsq : Squarefree n) (hn1 : 1 < n) :
    ¬ IsSquare n := by
  rintro ⟨k, rfl⟩; obtain rfl : k = 1 := Nat.isUnit_iff.mp (hsq k dvd_rfl); omega

private lemma two_le_cardFactors_of_nonprime {n : ℕ} (hsq : Squarefree n) (hnp : ¬ n.Prime)
    (hn1 : 1 < n) : 2 ≤ ArithmeticFunction.cardFactors n := by
  have h1 : ArithmeticFunction.cardFactors n ≠ 1 := by
    rwa [ne_eq, squarefree_cardFactors_eq_one_iff_prime hsq]
  have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn1
  omega

private lemma exists_unit_castHom_eq_of_coprime_mul {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂)
    (hcop : m₁.Coprime m₂) {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} (u₁ : (ZMod m₁)ˣ) (u₂ : (ZMod m₂)ˣ) :
    ∃ u : (ZMod n)ˣ, ZMod.castHom hm₁ (ZMod m₁) (u : ZMod n) = (u₁ : ZMod m₁) ∧
      ZMod.castHom hm₂ (ZMod m₂) (u : ZMod n) = (u₂ : ZMod m₂) := by
  let up := (chineseRemainderUnits hcop).symm (u₁, u₂); let e := ZMod.ringEquivCongr hn.symm
  have hp := (chineseRemainderUnits hcop).apply_symm_apply (u₁, u₂)
  refine ⟨Units.map e.toRingHom.toMonoidHom up, ?_, ?_⟩
  · exact (RingHom.congr_fun (RingHom.ext_zmod ((ZMod.castHom hm₁ (ZMod m₁)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁))) (up : ZMod (m₁ * m₂))).trans
      ((fst_chineseRemainderUnits_val hcop (hm₁ := dvd_mul_right m₁ m₂) up).symm.trans
        (congrArg (fun p ↦ (p.1 : ZMod m₁)) hp))
  · exact (RingHom.congr_fun (RingHom.ext_zmod ((ZMod.castHom hm₂ (ZMod m₂)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂))) (up : ZMod (m₁ * m₂))).trans
      ((snd_chineseRemainderUnits_val hcop (hm₂ := dvd_mul_left m₂ m₁) up).symm.trans
        (congrArg (fun p ↦ (p.2 : ZMod m₂)) hp))

private lemma eq_of_castHom_eq_of_coprime_mul {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂)
    (hcop : m₁.Coprime m₂) {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {a b : ZMod n}
    (h₁ : ZMod.castHom hm₁ (ZMod m₁) a = ZMod.castHom hm₁ (ZMod m₁) b)
    (h₂ : ZMod.castHom hm₂ (ZMod m₂) a = ZMod.castHom hm₂ (ZMod m₂) b) : a = b := by
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop); apply e.injective
  have hc₁ : (RingHom.fst _ _).comp e.toRingHom = ZMod.castHom hm₁ (ZMod m₁) :=
    RingHom.ext_zmod _ _
  have hc₂ : (RingHom.snd _ _).comp e.toRingHom = ZMod.castHom hm₂ (ZMod m₂) :=
    RingHom.ext_zmod _ _
  ext <;> [change ((RingHom.fst _ _).comp e.toRingHom) a = ((RingHom.fst _ _).comp e.toRingHom) b;
    change ((RingHom.snd _ _).comp e.toRingHom) a = ((RingHom.snd _ _).comp e.toRingHom) b] <;>
    [rw [hc₁]; rw [hc₂]] <;> assumption

private lemma eq_zero_of_squarefree_of_forall_prime_not_coprime {n : ℕ} (hsq : Squarefree n)
    {x : ZMod n} (hnot : ∀ p : ℕ, p.Prime → p ∣ n → ¬ x.val.Coprime p) : x = 0 := by
  have hn0 : n ≠ 0 := hsq.ne_zero; have : NeZero n := ⟨hn0⟩; by_contra hx0
  have hxv0 : x.val ≠ 0 := fun h ↦ hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  refine hxv0 (Nat.eq_zero_of_dvd_of_lt ((Nat.factorization_le_iff_dvd hn0 hxv0).mp fun p ↦ ?_)
    x.val_lt)
  by_cases hp : p.Prime ∧ p ∣ n
  · have h := hnot p hp.1 hp.2; rw [Nat.coprime_comm, hp.1.coprime_iff_not_dvd, not_not] at h
    rw [Nat.factorization_eq_one_of_squarefree hsq hp.1 hp.2]
    exact (hp.1.dvd_iff_one_le_factorization hxv0).mp h
  · rw [not_and] at hp
    have h0 : n.factorization p = 0 := if hpp : p.Prime then
      Nat.factorization_eq_zero_of_not_dvd (hp hpp) else
      Finsupp.notMem_support_iff.mp fun hs ↦
        hpp (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hs))
    omega

private lemma sum_fin_length_map {α β M : Type*} [AddCommMonoid M] (f : α → β) (S : List α)
    (F : Fin (S.map f).length → M) :
    ∑ i : Fin (S.map f).length, F i = ∑ j : Fin S.length, F (j.cast (List.length_map f).symm) :=
  Finset.sum_bij (fun i _ ↦ i.cast (List.length_map f)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨j.cast (List.length_map f).symm, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma card_filter_fin_map {α β : Type*} (f : α → β) (S : List α) (P : β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (S.map f).length ↦ P (S.map f)[i]).card =
      (Finset.univ.filter fun j : Fin S.length ↦ P (f S[j])).card :=
  Finset.card_bij (fun i _ ↦ i.cast (List.length_map f)) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    fun j hj ↦ ⟨j.cast (List.length_map f).symm, by simpa using hj, rfl⟩

private lemma filter_castHom_ne_zero_eq_filter_coprime {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hdvd : p ∣ n) (S : List (ZMod n)) :
    (Finset.univ.filter fun i : Fin S.length ↦ ZMod.castHom hdvd (ZMod p) S[i] ≠ 0) =
      Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    val_coprime_prime_iff_castHom_ne_zero hp hdvd]

private lemma card_filter_fin_getElem_eq_length_filter {α : Type*} (P : α → Prop)
    [DecidablePred P] :
    ∀ S : List α,
      (Finset.univ.filter fun i : Fin S.length ↦ P S[i]).card =
        (S.filter (fun x ↦ decide (P x))).length
  | [] => by simp
  | x :: xs => by
    have ih := card_filter_fin_getElem_eq_length_filter P xs
    rw [Finset.card_filter]; change (∑ i : Fin (xs.length + 1), if P (x :: xs)[i] then 1 else 0) = _
    rw [Fin.sum_univ_succ, ← Finset.card_filter]
    have htl : (Finset.univ.filter fun j : Fin xs.length ↦ P (x :: xs)[j.succ]).card =
        (xs.filter (fun y ↦ decide (P y))).length := ih
    rw [htl]; change (if P x then 1 else 0) + (xs.filter (fun y ↦ decide (P y))).length =
      ((x :: xs).filter (fun y ↦ decide (P y))).length
    by_cases hx : P x <;> simp [List.filter, hx, Nat.add_comm]

private lemma exists_castHom_ne_zero_le_one_of_not_forall_coprime {n : ℕ} [NeZero n]
    {S : List (ZMod n)}
    (hnot : ¬ ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    ∃ p : ℕ, p.Prime ∧ ∃ hp : p ∣ n,
      (S.filter (fun x ↦ decide (ZMod.castHom hp (ZMod p) x ≠ 0))).length ≤ 1 := by
  push Not at hnot; obtain ⟨p, hp, hdvd, hlt⟩ := hnot; refine ⟨p, hp, hdvd, ?_⟩
  rw [← card_filter_fin_getElem_eq_length_filter (fun x ↦ ZMod.castHom hdvd (ZMod p) x ≠ 0) S,
    filter_castHom_ne_zero_eq_filter_coprime hp hdvd S]; omega

private lemma dvd_of_mem_filter_not_castHom {n p : ℕ} (hdvd : p ∣ n) (S : List (ZMod n)) :
    ∀ x ∈ S.filter (fun x ↦ !decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)),
      (p : ZMod n) ∣ x := fun x hx ↦ by
  have hbx := (List.mem_filter.mp hx).2
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hbx
  exact (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x).mpr hbx

private lemma dvd_of_filter_castHom_length_eq_zero {n p : ℕ} (hdvd : p ∣ n) {B : List (ZMod n)}
    (hlen : (B.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length = 0) :
    ∀ x ∈ B, (p : ZMod n) ∣ x := fun x hx ↦
  (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (not_not.mp (mt decide_eq_true
    (List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hlen) x hx)))

private lemma length_eq_length_filter_add {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.length = (L.filter p).length + (L.filter (fun x ↦ !p x)).length
  | [] => rfl
  | x :: L => by
    have ih := length_eq_length_filter_add p L
    cases hpx : p x <;> simp [List.filter, hpx, ih] <;> omega

private lemma perm_filter_append_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter (fun x ↦ !p x))
  | [] => .nil
  | x :: L => by
    have ih := perm_filter_append_not p L
    cases hpx : p x with
    | false => simpa [List.filter, hpx] using (ih.cons x).trans List.perm_middle.symm
    | true => simpa [List.filter, hpx] using ih.cons x

private lemma hasWeightedZeroSumSubseq_jacobiOneSet_of_dvd_castHom {n p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp : p.Prime) (hdvd : p ∣ n) {B : List (ZMod n)}
    (hBdvd : ∀ x ∈ B, (p : ZMod n) ∣ x)
    (hB' : AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / p))
      (B.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet n) B :=
  hasWeightedZeroSumSubseq_of_dvd_div_of_coprime hdvd (coprime_div_of_squarefree hsq hdvd) hBdvd
    (unitSet_subset_image_jacobiOneSet hn hdvd hp.not_isSquare
      (coprime_div_of_squarefree hsq hdvd)) hB'

private lemma hasWeightedZeroSumInfix_jacobiOneSet_of_dvd_castHom {n p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp : p.Prime) (hdvd : p ∣ n) {B : List (ZMod n)}
    (hBdvd : ∀ x ∈ B, (p : ZMod n) ∣ x)
    (hB' : AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / p))
      (B.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.HasWeightedZeroSumInfix (jacobiOneSet n) B :=
  hasWeightedZeroSumInfix_of_dvd_div_of_coprime hdvd (coprime_div_of_squarefree hsq hdvd) hBdvd
    (unitSet_subset_image_jacobiOneSet hn hdvd hp.not_isSquare
      (coprime_div_of_squarefree hsq hdvd)) hB'

private lemma hasWeightedZeroSumInfix_of_filter_eq_zero {n p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp : p.Prime) (hdvd : p ∣ n) {S B : List (ZMod n)} (hBinf : B <:+: S)
    (hBlen : 2 ^ ArithmeticFunction.cardFactors (n / p) ≤ B.length)
    (hBf0 : (B.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length = 0) :
    AddCommMonoid.HasWeightedZeroSumInfix (jacobiOneSet n) S := by
  have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
  exact (hasWeightedZeroSumInfix_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd
    (dvd_of_filter_castHom_length_eq_zero hdvd hBf0)
    (AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
      (unitSet_nonempty (n / p))
      (by rw [weightedConsecZeroSumConst_unitSet hm_odd, List.length_map]
          exact hBlen))).infix hBinf

/-! ### 2. Zero-sum criteria and constants for $S(n)$ -/

/-- For an odd squarefree modulus $n$ and a nonempty sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$
such that at least two terms of $S$ are coprime to each prime divisor $p \mid n$ and at most one
term of $S$ is a unit in $U(n)$, $S$ is an $S(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) {S : List (ZMod n)} (hSne : S ≠ [])
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card)
    (hunit : (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n).card ≤ 1) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet n) S := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.pos.ne') with rfl | hn1
  · exact AddCommMonoid.isWeightedZeroSumSeq_of_const_weight hSne (one_mem_jacobiOneSet 1)
      (Subsingleton.elim _ _)
  · have : NeZero n := ⟨hn.pos.ne'⟩
    by_cases hprime : n.Prime
    · have hsub : (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime n) ⊆
          Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [val_coprime_prime_iff_castHom_ne_zero hprime dvd_rfl, ZMod.castHom_self,
          RingHom.id_apply] at hi
        exact (mem_unitSet_prime_iff hprime).mpr hi
      have := (hcop n hprime dvd_rfl).trans (Finset.card_le_card hsub); omega
    · have hnsq : ¬ IsSquare n := not_isSquare_of_squarefree_of_one_lt hsq hn1
      obtain ⟨-, w₀, hw₀_u, hw₀_sum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp
        (isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd hn hn1 fun p hp hdvd ↦ by
          rw [filter_castHom_ne_zero_eq_filter_coprime hp hdvd]; exact hcop p hp hdvd)
      have hw₁_ex : ∃ w₁ : Fin S.length → ZMod n, (∀ i, w₁ i ∈ unitSet n) ∧
          (∑ i : Fin S.length, w₁ i • S[i] = 0) ∧
          (∀ i, S[i] ∈ unitSet n → w₁ i ∈ jacobiOneSet n) := by
        by_cases hneg : ∃ i₀ : Fin S.length, S[i₀] ∈ unitSet n ∧ jacobiSym (w₀ i₀) = -1
        · obtain ⟨i₀, hi₀_u, hi₀_j⟩ := hneg
          obtain ⟨c, hc_u, hc_j⟩ := exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare hn hnsq
          refine ⟨fun i ↦ c * w₀ i, fun i ↦ mul_mem_unitSet hc_u (hw₀_u i), ?_, fun i hi_u ↦ ?_⟩
          · rw [← mul_zero c, ← hw₀_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
          · obtain rfl : i = i₀ := Finset.card_le_one.mp hunit i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_u⟩)
              i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_u⟩)
            exact mem_jacobiOneSet_iff.mpr ⟨mul_mem_unitSet hc_u (hw₀_u i),
              by rw [jacobiSym_mul, hc_j, hi₀_j]; norm_num⟩
        · push Not at hneg
          exact ⟨w₀, hw₀_u, hw₀_sum, fun i hi_u ↦ mem_jacobiOneSet_iff.mpr ⟨hw₀_u i,
            (jacobiSym_eq_one_or_neg_one_of_mem_unitSet (hw₀_u i)).resolve_right (hneg i hi_u)⟩⟩
      obtain ⟨w₁, hw₁_u, hw₁_sum, hw₁_unit⟩ := hw₁_ex
      have hadj : ∀ i : Fin S.length, ∃ w ∈ jacobiOneSet n, w • S[i] = w₁ i • S[i] := fun i ↦ by
        by_cases hmem : w₁ i ∈ jacobiOneSet n
        · exact ⟨w₁ i, hmem, rfl⟩
        · have hnot_all := mt (mem_unitSet_iff_forall_prime_dvd hn.pos).mpr fun hu ↦
            hmem (hw₁_unit i hu)
          push Not at hnot_all; obtain ⟨q, hq, hq_dvd, hSi_q⟩ := hnot_all
          let m := n / q; have hm : m ∣ n := Nat.div_dvd_of_dvd hq_dvd
          have hn_eq : n = q * m := (Nat.mul_div_cancel' hq_dvd).symm
          have hm0 : m ≠ 0 := fun h0 ↦ hn.pos.ne' (by rw [hn_eq, h0, mul_zero])
          obtain ⟨_, hg_u, hg_j⟩ := exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare
            (hn.of_dvd_nat hq_dvd) hq.not_isSquare
          obtain ⟨ug, rfl⟩ := mem_unitSet_iff.mp hg_u
          obtain ⟨uw, huw_eq⟩ := mem_unitSet_iff.mp (hw₁_u i)
          obtain ⟨u, hfst, hsnd⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq
            (coprime_div_of_squarefree hsq hq_dvd) (hm₁ := hq_dvd) (hm₂ := hm)
            (ug * ZMod.unitsMap hq_dvd uw) (ZMod.unitsMap hm uw)
          refine ⟨(u : ZMod n), mem_jacobiOneSet_iff.mpr ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩,
            eq_of_castHom_eq_of_coprime_mul hn_eq (coprime_div_of_squarefree hsq hq_dvd)
              (hm₁ := hq_dvd) (hm₂ := hm) (by simp only [smul_eq_mul, map_mul, hSi_q, mul_zero])
              (by simp only [smul_eq_mul, map_mul, hsnd, ← huw_eq]; rfl)⟩
          have hj₁ : jacobiSym (ZMod.castHom hq_dvd (ZMod q) (u : ZMod n)) =
              -jacobiSym (ZMod.castHom hq_dvd (ZMod q) (w₁ i)) := by
            rw [hfst, Units.val_mul, jacobiSym_mul, hg_j, ← huw_eq]
            change -1 * jacobiSym (ZMod.castHom hq_dvd (ZMod q) (uw : ZMod n)) = _; ring
          have hj₂ : jacobiSym (ZMod.castHom hm (ZMod m) (u : ZMod n)) =
              jacobiSym (ZMod.castHom hm (ZMod m) (w₁ i)) := by rw [hsnd, ← huw_eq]; rfl
          rw [jacobiSym_mul_mod hn_eq hq.ne_zero hm0 (hm₁ := hq_dvd) (hm₂ := hm) (u : ZMod n),
            hj₁, hj₂, neg_mul, ← jacobiSym_mul_mod hn_eq hq.ne_zero hm0 (hm₁ := hq_dvd)
              (hm₂ := hm) (w₁ i),
            jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet (hw₁_u i) hmem]; norm_num
      choose w hw_mem hw_eq using hadj
      exact AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mpr ⟨hSne, w, hw_mem,
        (Finset.sum_congr rfl fun i _ ↦ hw_eq i).trans hw₁_sum⟩

/-- For an odd squarefree modulus $n > 1$, any sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$ with at
least two terms coprime to each prime divisor $p \mid n$ and at most one unit term is an
$S(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit_of_one_lt {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hn1 : 1 < n) {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card)
    (hunit : (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n).card ≤ 1) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet n) S := by
  have h2 := hcop n.minFac (Nat.minFac_prime hn1.ne') (Nat.minFac_dvd n)
  obtain ⟨i₀, -⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime n.minFac).card)
  exact isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit hn hsq
    (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt)) hcop hunit

/-- Sharp criterion for $S(n)$-weighted zero-sum sequences: if $n$ is odd and squarefree, every
prime divisor $p \mid n$ is coprime to at least two terms of $S$, and some prime divisor
$p \mid n$ with $p \ge 7$ is coprime to at least three terms of $S$, then $S$ is an
$S(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_jacobiOneSet_of_exists_prime_ge_seven {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card)
    (h3 : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 7 ≤ p ∧
      3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet n) S := by
  obtain ⟨p, hp, hdvd, hp7, hp3⟩ := h3
  have : NeZero n := ⟨hn.pos.ne'⟩; have : Fact p.Prime := ⟨hp⟩
  let m := n / p; have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd
  have hn_eq : n = p * m := (Nat.mul_div_cancel' hdvd).symm
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hn_eq ▸ hn.pos)
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm_pos.ne') with hm1 | hm1
  · have hnp : n = p := by rw [← hm1, mul_one] at hn_eq; exact hn_eq
    subst hnp; rw [jacobiOneSet_prime_eq_unitSquareSet hp]
    refine isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero_card hp hp7 ?_
    have hfilt : (Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0) =
        Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime n := by
      simpa [ZMod.castHom_self] using filter_castHom_ne_zero_eq_filter_coprime hp dvd_rfl S
    rwa [hfilt]
  · have hm_odd : Odd m := hn.of_dvd_nat hm
    have hcop_pm : p.Coprime m := coprime_div_of_squarefree hsq hdvd
    let πm := ZMod.castHom hm (ZMod m); let πp := ZMod.castHom hdvd (ZMod p)
    have hcop_m : ∀ q : ℕ, q.Prime → ∀ hqm : q ∣ m,
        2 ≤ (Finset.univ.filter fun i : Fin (S.map πm).length ↦
          ZMod.castHom hqm (ZMod q) (S.map πm)[i] ≠ 0).card := fun q hq hqm ↦ by
      rw [card_filter_fin_map πm S (fun y ↦ ZMod.castHom hqm (ZMod q) y ≠ 0)]
      have hfilt : (Finset.univ.filter fun j : Fin S.length ↦
          ZMod.castHom hqm (ZMod q) (πm S[j]) ≠ 0) =
          Finset.univ.filter fun j : Fin S.length ↦ S[j].val.Coprime q := by
        rw [← filter_castHom_ne_zero_eq_filter_coprime hq (dvd_trans hqm hm)]
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      exact hfilt ▸ hcop q hq (dvd_trans hqm hm)
    obtain ⟨hSmap_ne, v₀, hv₀_u, hv₀_sum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp
      (isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd hm_odd hm1 hcop_m)
    let v : Fin S.length → ZMod m := fun j ↦ v₀ (j.cast (List.length_map πm).symm)
    have hp3_map : 3 ≤ (Finset.univ.filter fun i : Fin (S.map πp).length ↦
        (S.map πp)[i] ≠ 0).card := by
      rw [card_filter_fin_map πp S (fun y ↦ y ≠ 0),
        filter_castHom_ne_zero_eq_filter_coprime hp hdvd S]; exact hp3
    obtain ⟨u₀, hu₀_u, hu₀_leg, hu₀_sum⟩ :=
      exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero_of_card_filter hp7 hp3_map
        (ε := fun i ↦ jacobiSym (v (i.cast (List.length_map πp))))
        fun i ↦ jacobiSym_eq_one_or_neg_one_of_mem_unitSet (hv₀_u _)
    let u : Fin S.length → ZMod p := fun j ↦ u₀ (j.cast (List.length_map πp).symm)
    have hglued : ∀ j : Fin S.length, ∃ w : (ZMod n)ˣ,
        πp (w : ZMod n) = u j ∧ πm (w : ZMod n) = v j := fun j ↦ by
      obtain ⟨up, hup⟩ := mem_unitSet_iff.mp (hu₀_u (j.cast (List.length_map πp).symm))
      obtain ⟨um, hum⟩ := mem_unitSet_iff.mp (hv₀_u (j.cast (List.length_map πm).symm))
      obtain ⟨w, hfst, hsnd⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq hcop_pm
        (hm₁ := hdvd) (hm₂ := hm) up um
      exact ⟨w, hfst.trans hup, hsnd.trans hum⟩
    choose w hw_p hw_m using hglued
    refine AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mpr
      ⟨by simpa using hSmap_ne, fun j ↦ (w j : ZMod n), fun j ↦ mem_jacobiOneSet_iff.mpr
        ⟨mem_unitSet_iff.mpr (w j).isUnit, ?_⟩, ?_⟩
    · have hu_jac : jacobiSym (u j) = jacobiSym (v j) := by
        rw [jacobiSym_prime_eq_legendreSym p (u j)]
        simpa [u, v] using hu₀_leg (j.cast (List.length_map πp).symm)
      rw [jacobiSym_mul_mod hn_eq hp.ne_zero hm_pos.ne' (hm₁ := hdvd) (hm₂ := hm) (w j : ZMod n),
        hw_p j, hw_m j, hu_jac]
      rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet (hv₀_u (j.cast (List.length_map πm).symm))
        with h | h <;> simp [v, h]
    · refine eq_of_castHom_eq_of_coprime_mul hn_eq hcop_pm (hm₁ := hdvd) (hm₂ := hm) ?_ ?_
      · simp only [map_sum, smul_eq_mul, map_mul, map_zero]
        calc ∑ j : Fin S.length, πp (w j : ZMod n) * πp S[j]
            = ∑ j : Fin S.length, u j • πp S[j] :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hw_p j, smul_eq_mul]
          _ = ∑ i : Fin (S.map πp).length, u₀ i • (S.map πp)[i] := by
              rw [sum_fin_length_map πp S]; exact Finset.sum_congr rfl fun j _ ↦ by simp [u]
          _ = 0 := hu₀_sum
      · simp only [map_sum, smul_eq_mul, map_mul, map_zero]
        calc ∑ j : Fin S.length, πm (w j : ZMod n) * πm S[j]
            = ∑ j : Fin S.length, v j • πm S[j] :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hw_m j, smul_eq_mul]
          _ = ∑ i : Fin (S.map πm).length, v₀ i • (S.map πm)[i] := by
              rw [sum_fin_length_map πm S]; exact Finset.sum_congr rfl fun j _ ↦ by simp [v]
          _ = 0 := hv₀_sum

/-- Corollary of `isWeightedZeroSumSeq_jacobiOneSet_of_exists_prime_ge_seven` when every
prime divisor of $n$ is at least $7$. -/
theorem isWeightedZeroSumSeq_jacobiOneSet_of_three_coprime {n : ℕ} (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card)
    (h3 : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet n) S :=
  let ⟨p, hp, hdvd, hp3⟩ := h3
  isWeightedZeroSumSeq_jacobiOneSet_of_exists_prime_ge_seven
    (squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7) hsq hcop ⟨p, hp, hdvd, h7 p hp hdvd, hp3⟩

/-- For every odd prime $p$, $D_{S(p)}(\mathbb{Z}/p\mathbb{Z}) = 3$. -/
theorem weightedDavenportConst_jacobiOneSet_prime {n : ℕ} (hp : n.Prime) (hn : Odd n) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiOneSet n) = 3 := by
  rw [jacobiOneSet_prime_eq_unitSquareSet hp, weightedDavenportConst_unitSquareSet_prime hp hn]

/-- For every odd prime $p$, $C_{S(p)}(\mathbb{Z}/p\mathbb{Z}) = 3$. -/
theorem weightedConsecZeroSumConst_jacobiOneSet_prime {n : ℕ} (hp : n.Prime) (hn : Odd n) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiOneSet n) = 3 := by
  rw [jacobiOneSet_prime_eq_unitSquareSet hp, weightedConsecZeroSumConst_unitSquareSet_prime hp hn]

private lemma isWeightedZeroSumSeq_jacobiOneSet_of_forall_two_coprime_of_three_le {n : ℕ}
    (hsq : Squarefree n) (hn1 : 1 < n) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    {S : List (ZMod n)} (hS3 : 3 ≤ S.length) (hS0 : (0 : ZMod n) ∉ S)
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet n) S := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  by_cases h3 : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
  · exact isWeightedZeroSumSeq_jacobiOneSet_of_three_coprime hsq h7 hcop h3
  · by_cases hunit : (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n).card ≤ 1
    · exact isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit_of_one_lt hn hsq hn1 hcop hunit
    · obtain ⟨i₁, hi₁, i₂, hi₂, h₁₂⟩ := Finset.one_lt_card.mp (by omega :
        1 < (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n).card)
      obtain ⟨i₃, -, hi₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
        rw [Finset.card_pair h₁₂, Finset.card_univ, Fintype.card_fin]; omega :
        ({i₁, i₂} : Finset (Fin S.length)).card < (Finset.univ : Finset (Fin S.length)).card)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₃_not
      have hS₃_0 : S[i₃] = 0 :=
        eq_zero_of_squarefree_of_forall_prime_not_coprime hsq fun p hp hdvd hcop3 ↦ by
          have hmem_c : ∀ i, S[i] ∈ unitSet n →
              i ∈ Finset.univ.filter fun j : Fin S.length ↦ S[j].val.Coprime p := fun i hi ↦ by
            rw [← filter_castHom_ne_zero_eq_filter_coprime hp hdvd S]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, (mem_unitSet_iff_forall_prime_dvd hn.pos).mp hi p hp hdvd⟩
          have hsub3 : {i₁, i₂, i₃} ⊆
              Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hmem_c _ (Finset.mem_filter.mp hi₁).2
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hmem_c _ (Finset.mem_filter.mp hi₂).2
              · rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₃, hcop3⟩
          have hcard3 : ({i₁, i₂, i₃} : Finset (Fin S.length)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h₁₂, ne_comm.mp hi₃_not.1]),
              Finset.card_pair (ne_comm.mp hi₃_not.2)]
          exact False.elim (h3 ⟨p, hp, hdvd, hcard3 ▸ Finset.card_le_card hsub3⟩)
      exact False.elim (hS0 (hS₃_0 ▸ List.getElem_mem i₃.2))

/-- Exact evaluation of $D_{S(n)}(\mathbb{Z}/n\mathbb{Z}) = \Omega(n) + 1$ for non-prime
squarefree $n$ whose prime divisors are at least $7$ (including $n = 1$). -/
theorem weightedDavenportConst_jacobiOneSet {n : ℕ} (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiOneSet n) =
      ArithmeticFunction.cardFactors n + 1 := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.pos.ne') with rfl | hn1
  · simp [AddCommMonoid.weightedDavenportConst_eq_one_iff.mpr (zero_mem_jacobiOneSet_iff.mpr rfl)]
  · have : NeZero n := ⟨hn.pos.ne'⟩; have hΩ2 := two_le_cardFactors_of_nonprime hsq hnp hn1
    refine le_antisymm (AddCommMonoid.weightedDavenportConst_le_of_forall (by omega)
      fun S hSlen ↦ ?_) ?_
    swap
    · rw [← weightedDavenportConst_unitSet hn]
      exact AddCommMonoid.weightedDavenportConst_anti (jacobiOneSet_nonempty n)
        (jacobiOneSet_subset_unitSet n)
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem (jacobiOneSet_nonempty n) h0
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · exact (isWeightedZeroSumSeq_jacobiOneSet_of_forall_two_coprime_of_three_le hsq hn1 h7
        (by omega) h0 hcop).hasWeightedZeroSumSubseq
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let T : List (ZMod n) := S.filter (fun x ↦ !b x)
      have hT_len : ArithmeticFunction.cardFactors (n / p) + 1 ≤ T.length := by
        have hsum := length_eq_length_filter_add b S
        have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
        change S.length = (S.filter b).length + T.length at hsum
        change (S.filter b).length ≤ 1 at hflen; omega
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
      refine (hasWeightedZeroSumSubseq_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd
        (dvd_of_mem_filter_not_castHom hdvd S)
        (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
          (unitSet_nonempty (n / p)) (by
            rw [weightedDavenportConst_unitSet hm_odd, List.length_map]; exact hT_len))).sublist
        List.filter_sublist

/-- Exact evaluation of $C_{S(n)}(\mathbb{Z}/n\mathbb{Z}) = 2^{\Omega(n)}$ for non-prime
squarefree $n$ whose prime divisors are at least $7$ (including $n = 1$). -/
theorem weightedConsecZeroSumConst_jacobiOneSet {n : ℕ} (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiOneSet n) =
      2 ^ ArithmeticFunction.cardFactors n := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.pos.ne') with rfl | hn1
  · simp [AddCommMonoid.weightedConsecZeroSumConst_eq_one_iff.mpr
      (zero_mem_jacobiOneSet_iff.mpr rfl)]
  · have : NeZero n := ⟨hn.pos.ne'⟩; have hΩ2 := two_le_cardFactors_of_nonprime hsq hnp hn1
    refine le_antisymm (AddCommMonoid.weightedConsecZeroSumConst_le_of_forall
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) fun S hSlen ↦ ?_) ?_
    swap
    · rw [← weightedConsecZeroSumConst_unitSet hn]
      exact AddCommMonoid.weightedConsecZeroSumConst_anti (jacobiOneSet_nonempty n)
        (jacobiOneSet_subset_unitSet n)
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem (jacobiOneSet_nonempty n) h0
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · have hS4 : 4 ≤ S.length := by
        have : 2 ^ 2 ≤ 2 ^ ArithmeticFunction.cardFactors n := Nat.pow_le_pow_right (by decide) hΩ2
        omega
      exact (isWeightedZeroSumSeq_jacobiOneSet_of_forall_two_coprime_of_three_le hsq hn1 h7
        (by omega) h0 hcop).hasWeightedZeroSumInfix
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let r := 2 ^ ArithmeticFunction.cardFactors (n / p)
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hpow_eq : 2 ^ ArithmeticFunction.cardFactors n = r + r := by
        dsimp only [r]; rw [← hdiv]; ring
      let B₁ := S.take r; let B₂ := S.drop r
      have hf_sum : (B₁.filter b).length + (B₂.filter b).length ≤ 1 := by
        have h1 : (S.filter b).length ≤ 1 := hflen
        rwa [← List.take_append_drop r S, List.filter_append, List.length_append] at h1
      by_cases hB₁0 : (B₁.filter b).length = 0
      · exact hasWeightedZeroSumInfix_of_filter_eq_zero hn hsq hp hdvd (B := B₁)
          (List.take_prefix r S).isInfix
          (by dsimp [B₁]; rw [List.length_take, hSlen, hpow_eq]; omega) hB₁0
      · exact hasWeightedZeroSumInfix_of_filter_eq_zero hn hsq hp hdvd (B := B₂)
          (List.drop_suffix r S).isInfix
          (by dsimp [B₂]; rw [List.length_drop, hSlen, hpow_eq]; omega)
          (by change (B₂.filter b).length = 0; omega)

/-! ### 3. $D$-extremal sequences for $S(n)$ and the $\Omega(n) = 2$ discrepancy -/

private lemma hasWeightedZeroSumSubseq_pair_iff {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {x₁ x₂ : M} :
    AddCommMonoid.HasWeightedZeroSumSubseq A [x₁, x₂] ↔
      (∃ a ∈ A, a • x₁ = 0) ∨ (∃ a ∈ A, a • x₂ = 0) ∨
        AddCommMonoid.IsWeightedZeroSumSeq A [x₁, x₂] := by
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]
  refine ⟨fun ⟨T, hT, hTwzs⟩ ↦ ?_, ?_⟩
  · cases hT with
    | cons _ hsub =>
      rcases List.sublist_singleton.mp hsub with rfl | rfl
      · exact absurd rfl hTwzs.ne_nil
      · exact Or.inr (Or.inl (AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hTwzs))
    | cons_cons _ hsub =>
      rcases List.sublist_singleton.mp hsub with rfl | rfl
      · exact Or.inl (AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hTwzs)
      · exact Or.inr (Or.inr hTwzs)
  · rintro (h₁ | h₂ | h₁₂)
    · exact ⟨[x₁], .cons_cons x₁ (List.nil_sublist _),
        AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₁⟩
    · exact ⟨[x₂], .cons x₁ (.refl _), AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₂⟩
    · exact ⟨[x₁, x₂], .refl _, h₁₂⟩

private lemma opposite_jacobi_coset_iff {n : ℕ} {x y : ZMod n} (hx : x ∈ unitSet n)
    (hy : y ∈ unitSet n) :
    y * x⁻¹ ∈ unitSet n \ jacobiOneSet n ↔
      (x ∈ jacobiOneSet n ∧ y ∈ unitSet n \ jacobiOneSet n) ∨
        (x ∈ unitSet n \ jacobiOneSet n ∧ y ∈ jacobiOneSet n) := by
  refine ⟨fun hq ↦ ?_, fun h ↦ ?_⟩
  · have hmul : jacobiSym y * jacobiSym x = -1 := by
      have hj := jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hq.1 hq.2
      rwa [jacobiSym_mul, jacobiSym_inv hx] at hj
    rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hx with hx1 | hx1
    · refine Or.inl ⟨mem_jacobiOneSet_iff.mpr ⟨hx, hx1⟩, hy, fun hy_j ↦ ?_⟩
      rw [(mem_jacobiOneSet_iff.mp hy_j).2, hx1] at hmul; norm_num at hmul
    · refine Or.inr ⟨⟨hx, fun hx_j ↦ by have := (mem_jacobiOneSet_iff.mp hx_j).2; omega⟩,
        mem_jacobiOneSet_iff.mpr ⟨hy, (jacobiSym_eq_one_or_neg_one_of_mem_unitSet hy).resolve_right
          fun hy1 ↦ by rw [hy1, hx1] at hmul; norm_num at hmul⟩⟩
  · rcases h with ⟨hxS, hyN⟩ | ⟨hxN, hyS⟩
    · refine ⟨mul_mem_unitSet hyN.1 (inv_mem_unitSet hx), fun hm ↦ ?_⟩
      have hj := (mem_jacobiOneSet_iff.mp hm).2
      rw [jacobiSym_mul, jacobiSym_inv hx, (mem_jacobiOneSet_iff.mp hxS).2,
        jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hyN.1 hyN.2] at hj
      norm_num at hj
    · refine ⟨mul_mem_unitSet hy (inv_mem_unitSet hx), fun hm ↦ ?_⟩
      have hj := (mem_jacobiOneSet_iff.mp hm).2
      rw [jacobiSym_mul, jacobiSym_inv hx, (mem_jacobiOneSet_iff.mp hyS).2,
        jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hxN.1 hxN.2] at hj
      norm_num at hj

/-- Avoidance criterion for a unit pair $[x_1, x_2]$ with respect to $S(n)$. -/
theorem not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff {n : ℕ} {x₁ x₂ : ZMod n}
    (hx₁ : x₁ ∈ unitSet n) (hx₂ : x₂ ∈ unitSet n) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet n) [x₁, x₂] ↔
      -x₂ * x₁⁻¹ ∈ unitSet n \ jacobiOneSet n := by
  rw [hasWeightedZeroSumSubseq_pair_iff]
  have hquot_u : -x₂ * x₁⁻¹ ∈ unitSet n :=
    mul_mem_unitSet (neg_mem_unitSet_iff.mpr hx₂) (inv_mem_unitSet hx₁)
  by_cases hn1 : n = 1
  · subst hn1
    refine iff_of_false (fun h ↦ h (Or.inl ⟨1, one_mem_jacobiOneSet 1, Subsingleton.elim _ _⟩)) ?_
    rintro ⟨-, hnot⟩
    exact hnot (Subsingleton.elim (1 : ZMod 1) (-x₂ * x₁⁻¹) ▸ one_mem_jacobiOneSet 1)
  · have hsing : ∀ x ∈ unitSet n, ¬ ∃ a ∈ jacobiOneSet n, a • x = 0 := fun x hx ⟨a, ha, hax⟩ ↦
      hn1 (zero_mem_unitSet_iff.mp
        ((by simpa [smul_eq_mul] using hax) ▸ mul_mem_unitSet (mem_jacobiOneSet_iff.mp ha).1 hx))
    rw [not_or, not_or, iff_true_intro (hsing x₁ hx₁), iff_true_intro (hsing x₂ hx₂), true_and,
      true_and, Set.mem_sdiff, iff_true_intro hquot_u, true_and,
      AddCommMonoid.isWeightedZeroSumSeq_pair_iff]
    refine not_congr ⟨fun ⟨a₁, ha₁, a₂, ha₂, hsum⟩ ↦ ?_, fun hm ↦ ⟨-x₂ * x₁⁻¹, hm, 1,
      one_mem_jacobiOneSet n, by
        simp only [smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₁, mul_one, one_mul,
          neg_add_cancel]⟩⟩
    have h1 : a₁ * x₁ = a₂ * (-x₂) := by simpa [smul_eq_mul, add_eq_zero_iff_eq_neg] using hsum
    have heq : -x₂ * x₁⁻¹ = a₂⁻¹ * a₁ := by
      calc -x₂ * x₁⁻¹ = a₂⁻¹ * (a₂ * (-x₂)) * x₁⁻¹ := by
            rw [← mul_assoc, inv_mul_of_mem_unitSet (mem_jacobiOneSet_iff.mp ha₂).1, one_mul]
        _ = a₂⁻¹ * a₁ * (x₁ * x₁⁻¹) := by rw [← h1]; ring
        _ = a₂⁻¹ * a₁ := by rw [mul_inv_of_mem_unitSet hx₁, mul_one]
    exact heq ▸ mul_mem_jacobiOneSet (inv_mem_jacobiOneSet ha₂) ha₁

/-- Opposite-coset avoidance criterion for a unit pair $[x_1, x_2]$ with respect to $S(n)$. -/
theorem not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff_opposite {n : ℕ} {x₁ x₂ : ZMod n}
    (hx₁ : x₁ ∈ unitSet n) (hx₂ : x₂ ∈ unitSet n) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet n) [x₁, x₂] ↔
      (x₁ ∈ jacobiOneSet n ∧ -x₂ ∈ unitSet n \ jacobiOneSet n) ∨
        (x₁ ∈ unitSet n \ jacobiOneSet n ∧ -x₂ ∈ jacobiOneSet n) :=
  (not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff hx₁ hx₂).trans
    (opposite_jacobi_coset_iff hx₁ (neg_mem_unitSet_iff.mpr hx₂))

/-- For odd squarefree $n$, $[x_1, x_2]$ has a $U(n)$-weighted zero-sum subsequence yet avoids
$S(n)$-weighted zero-sum subsequences iff $x_1, x_2 \in U(n)$ and $-x_2 x_1^{-1} \in U(n) \setminus
S(n)$. -/
theorem hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) {x₁ x₂ : ZMod n} :
    AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) [x₁, x₂] ∧
        ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet n) [x₁, x₂] ↔
      x₁ ∈ unitSet n ∧ x₂ ∈ unitSet n ∧ -x₂ * x₁⁻¹ ∈ unitSet n \ jacobiOneSet n := by
  refine ⟨fun ⟨hU, hnotS⟩ ↦ ?_, fun ⟨hx₁, hx₂, hq⟩ ↦ ⟨?_, ?_⟩⟩
  · have : NeZero n := ⟨hn.pos.ne'⟩
    have hsing_u : ∀ x : ZMod n, x ≠ 0 → ¬ ∃ a ∈ unitSet n, a • x = 0 := fun x hx ⟨a, ha, hax⟩ ↦
      hx (by
        obtain ⟨u, rfl⟩ := mem_unitSet_iff.mp ha
        exact (Units.mul_right_eq_zero u).mp (by simpa [smul_eq_mul] using hax))
    have hx₁0 : x₁ ≠ 0 := fun h ↦ hnotS (AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem
      (jacobiOneSet_nonempty n) (by subst h; exact List.mem_cons_self))
    have hx₂0 : x₂ ≠ 0 := fun h ↦ hnotS (AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem
      (jacobiOneSet_nonempty n) (by subst h; exact List.mem_cons_of_mem _ List.mem_cons_self))
    rcases hasWeightedZeroSumSubseq_pair_iff.mp hU with h | h | hwzs
    · exact absurd h (hsing_u x₁ hx₁0)
    · exact absurd h (hsing_u x₂ hx₂0)
    · obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mp hwzs
      have hunit_of : ∀ y₁ y₂ b₁ b₂ : ZMod n, b₁ ∈ unitSet n → b₂ ∈ unitSet n →
          b₁ * y₁ + b₂ * y₂ = 0 → ([y₁, y₂] : List (ZMod n)).Perm [x₁, x₂] →
          y₁ ∈ unitSet n := fun y₁ y₂ b₁ b₂ hb₁ hb₂ hsumy hperm ↦ by
        by_contra hy₁_not
        have hnot_all := mt (mem_unitSet_iff_forall_prime_dvd hn.pos).mpr hy₁_not
        push Not at hnot_all; obtain ⟨p, hp, hdvd, hy₁_p⟩ := hnot_all
        have : Fact p.Prime := ⟨hp⟩; let πp := ZMod.castHom hdvd (ZMod p)
        have hπ_sum : πp b₁ * πp y₁ + πp b₂ * πp y₂ = 0 := by
          simpa only [map_add, map_mul, map_zero] using congrArg πp hsumy
        rw [hy₁_p, mul_zero, zero_add] at hπ_sum
        have hy₂_p : πp y₂ = 0 := (mul_eq_zero.mp hπ_sum).resolve_left
          ((mem_unitSet_iff_forall_prime_dvd hn.pos).mp hb₂ p hp hdvd)
        have hp_dvd : ∀ z ∈ ([y₁, y₂] : List (ZMod n)), (p : ZMod n) ∣ z := fun z hz ↦ by
          rw [ZMod.natCast_dvd_iff_castHom_eq_zero hdvd]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy₁_p
          · rw [List.mem_singleton.mp hz]; exact hy₂_p
        let hm := Nat.div_dvd_of_dvd hdvd; let πm := ZMod.castHom hm (ZMod (n / p))
        exact hnotS ((hasWeightedZeroSumSubseq_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd hp_dvd
          (by rw [← image_castHom_unitSet hm]
              exact ((AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mpr
                ⟨b₁, hb₁, b₂, hb₂, hsumy⟩).map_ringHom πm).hasWeightedZeroSumSubseq)).perm hperm)
      have hx₁_u := hunit_of x₁ x₂ a₁ a₂ ha₁ ha₂ (by simpa [smul_eq_mul] using hsum) (.refl _)
      have hx₂_u := hunit_of x₂ x₁ a₂ a₁ ha₂ ha₁ (by simpa [smul_eq_mul, add_comm] using hsum)
        (List.Perm.swap x₁ x₂ [])
      exact ⟨hx₁_u, hx₂_u,
        (not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff hx₁_u hx₂_u).mp hnotS⟩
  · exact (AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mpr
      ⟨-x₂ * x₁⁻¹, mul_mem_unitSet (neg_mem_unitSet_iff.mpr hx₂) (inv_mem_unitSet hx₁),
        1, one_mem_unitSet n, by
          simp only [smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₁, mul_one, one_mul,
            neg_add_cancel]⟩).hasWeightedZeroSumSubseq
  · exact (not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff hx₁ hx₂).mpr hq

/-- Opposite-coset form of `hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff`. -/
theorem hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff_opposite {n : ℕ}
    (hn : Odd n) (hsq : Squarefree n) {x₁ x₂ : ZMod n} :
    AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) [x₁, x₂] ∧
        ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet n) [x₁, x₂] ↔
      (x₁ ∈ jacobiOneSet n ∧ -x₂ ∈ unitSet n \ jacobiOneSet n) ∨
        (x₁ ∈ unitSet n \ jacobiOneSet n ∧ -x₂ ∈ jacobiOneSet n) := by
  rw [hasWeightedZeroSumSubseq_unitSet_and_not_jacobiOneSet_pair_iff hn hsq]
  refine ⟨fun ⟨hx₁, hx₂, hq⟩ ↦ (opposite_jacobi_coset_iff hx₁ (neg_mem_unitSet_iff.mpr hx₂)).mp hq,
    fun h ↦ ?_⟩
  rcases h with ⟨hx₁, hx₂N⟩ | ⟨hx₁N, hx₂⟩
  · have hx₁_u := (mem_jacobiOneSet_iff.mp hx₁).1; have hx₂_u := neg_mem_unitSet_iff.mp hx₂N.1
    exact ⟨hx₁_u, hx₂_u,
      (opposite_jacobi_coset_iff hx₁_u (neg_mem_unitSet_iff.mpr hx₂_u)).mpr (Or.inl ⟨hx₁, hx₂N⟩)⟩
  · have hx₂_u := neg_mem_unitSet_iff.mp (mem_jacobiOneSet_iff.mp hx₂).1
    exact ⟨hx₁N.1, hx₂_u,
      (opposite_jacobi_coset_iff hx₁N.1 (neg_mem_unitSet_iff.mpr hx₂_u)).mpr (Or.inr ⟨hx₁N, hx₂⟩)⟩

private lemma isDExtremalSeq_unitSet_of_jacobiOneSet_case1 {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hnp : ¬ n.Prime) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    {S : List (ZMod n)} (hS : AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S)
    (hcase : ∃ p : ℕ, p.Prime ∧ ∃ hp : p ∣ n,
      (S.filter (fun x ↦ decide (ZMod.castHom hp (ZMod p) x ≠ 0))).length ≤ 1) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S := by
  have : NeZero n := ⟨hn.pos.ne'⟩; obtain ⟨hlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hS
  rw [weightedDavenportConst_jacobiOneSet hnp hsq h7] at hlen; obtain ⟨p, hp, hdvd, hflen⟩ := hcase
  let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
  let T : List (ZMod n) := S.filter (fun x ↦ !b x)
  have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
  let πm := ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
  have hT_not : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / p)) (T.map πm) :=
    fun hsub ↦ hnot ((hasWeightedZeroSumSubseq_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd
      (dvd_of_mem_filter_not_castHom hdvd S) hsub).sublist List.filter_sublist)
  have hsum := length_eq_length_filter_add b S
  change S.length = (S.filter b).length + T.length at hsum
  have hFb_ne0 : (S.filter b).length ≠ 0 := fun h0 ↦ hT_not
    (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le (unitSet_nonempty (n / p))
      (by rw [weightedDavenportConst_unitSet hm_odd, List.length_map]; omega))
  have hFb_eq1 : (S.filter b).length = 1 := by
    change (S.filter b).length ≤ 1 at hflen; omega
  obtain ⟨y, hy_eq⟩ := List.length_eq_one_iff.mp hFb_eq1
  have hperm : S.Perm (y :: T) := by simpa [hy_eq, T] using perm_filter_append_not b S
  have hy : ¬ ((p : ZMod n) ∣ y) := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd y).mp
    (of_decide_eq_true (List.mem_filter.mp (hy_eq ▸ List.mem_singleton_self y : y ∈ S.filter b)).2)
  have hT_ext : AddCommMonoid.IsDExtremalSeq (unitSet (n / p)) (T.map πm) :=
    AddCommMonoid.isDExtremalSeq_iff.mpr
      ⟨by rw [weightedDavenportConst_unitSet hm_odd, List.length_map]; omega, hT_not⟩
  exact isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd (coprime_div_of_squarefree hsq hdvd)
    hperm hy (dvd_of_mem_filter_not_castHom hdvd S) hT_ext

/-- If $n$ is squarefree with every prime divisor at least $7$ and $\Omega(n) \ge 3$, then every
$D$-extremal sequence for $S(n)$ is $D$-extremal for $U(n)$. -/
theorem isDExtremalSeq_unitSet_of_jacobiOneSet {n : ℕ} {S : List (ZMod n)} (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    (hS : AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S)
    (hΩ : 3 ≤ ArithmeticFunction.cardFactors n) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hn1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
  have hnp : ¬ n.Prime := fun hp ↦ by
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hΩ; omega
  by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
  · obtain ⟨hSlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hS
    rw [weightedDavenportConst_jacobiOneSet hnp hsq h7] at hSlen
    exact False.elim (hnot (isWeightedZeroSumSeq_jacobiOneSet_of_forall_two_coprime_of_three_le
      hsq hn1 h7 (by omega) (fun h0 ↦ hnot (AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem
        (jacobiOneSet_nonempty n) h0)) hcop).hasWeightedZeroSumSubseq)
  · exact isDExtremalSeq_unitSet_of_jacobiOneSet_case1 hn hsq hnp h7 hS
      (exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop)

/-- If $n$ is squarefree with every prime divisor at least $7$ and $\Omega(n) = 2$, then every
$D$-extremal sequence for $S(n)$ is either $D$-extremal for $U(n)$ or a pair $[x_1, x_2]$ with
$x_1 \in S(n)$, $-x_2 \in U(n) \setminus S(n)$ or $x_1 \in U(n) \setminus S(n)$, $-x_2 \in S(n)$. -/
theorem isDExtremalSeq_jacobiOneSet_of_cardFactors_eq_two {n : ℕ} {S : List (ZMod n)}
    (hsq : Squarefree n) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    (hS : AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S)
    (hΩ : ArithmeticFunction.cardFactors n = 2) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S ∨
      ∃ x₁ x₂ : ZMod n, S = [x₁, x₂] ∧
        ((x₁ ∈ jacobiOneSet n ∧ -x₂ ∈ unitSet n \ jacobiOneSet n) ∨
          (x₁ ∈ unitSet n \ jacobiOneSet n ∧ -x₂ ∈ jacobiOneSet n)) := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hnp : ¬ n.Prime := fun hp ↦ by
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hΩ; omega
  obtain ⟨hlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hS
  by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
  · by_cases h3 : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · exact absurd (isWeightedZeroSumSeq_jacobiOneSet_of_three_coprime hsq h7 hcop
        h3).hasWeightedZeroSumSubseq hnot
    · rw [weightedDavenportConst_jacobiOneSet hnp hsq h7, hΩ] at hlen
      obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.mp (by omega : S.length = 2)
      have hall_cop : ∀ p : ℕ, p.Prime → p ∣ n → x₁.val.Coprime p ∧ x₂.val.Coprime p :=
        fun p hp hdvd ↦ by
          have hle2 : (Finset.univ.filter fun i : Fin ([x₁, x₂] : List (ZMod n)).length ↦
              ([x₁, x₂] : List (ZMod n))[i].val.Coprime p).card ≤
              (Finset.univ : Finset (Fin ([x₁, x₂] : List (ZMod n)).length)).card :=
            Finset.card_le_univ _
          have hfeq : (Finset.univ.filter fun i : Fin ([x₁, x₂] : List (ZMod n)).length ↦
              ([x₁, x₂] : List (ZMod n))[i].val.Coprime p) = Finset.univ :=
            Finset.eq_univ_of_card _ (le_antisymm hle2 (by simpa using hcop p hp hdvd))
          have hall := Finset.eq_univ_iff_forall.mp hfeq
          exact ⟨(Finset.mem_filter.mp (hall 0)).2, (Finset.mem_filter.mp (hall 1)).2⟩
      exact Or.inr ⟨x₁, x₂, rfl, (not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff_opposite
        ((mem_unitSet_iff_forall_prime_dvd hn.pos).mpr fun p hp hdvd ↦
          (val_coprime_prime_iff_castHom_ne_zero hp hdvd x₁).mp (hall_cop p hp hdvd).1)
        ((mem_unitSet_iff_forall_prime_dvd hn.pos).mpr fun p hp hdvd ↦
          (val_coprime_prime_iff_castHom_ne_zero hp hdvd x₂).mp (hall_cop p hp hdvd).2)).mp hnot⟩
  · exact Or.inl (isDExtremalSeq_unitSet_of_jacobiOneSet_case1 hn hsq hnp h7 hS
      (exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop))

/-- For non-prime squarefree $n$ with every prime divisor at least $7$ and $\Omega(n) \ge 3$,
$S$ is $D$-extremal for $S(n)$ iff $S$ is $D$-extremal for $U(n)$. -/
theorem isDExtremalSeq_jacobiOneSet_iff_unitSet {n : ℕ} (hsq : Squarefree n) (hnp : ¬ n.Prime)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) (hΩ : 3 ≤ ArithmeticFunction.cardFactors n)
    {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S :=
  ⟨fun hS ↦ isDExtremalSeq_unitSet_of_jacobiOneSet hsq h7 hS hΩ, fun hU ↦
    hU.of_subset_of_weightedDavenportConst_eq (jacobiOneSet_subset_unitSet n)
      ((weightedDavenportConst_jacobiOneSet hnp hsq h7).trans
        (weightedDavenportConst_unitSet (squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7)).symm)⟩

/-- For squarefree $n$ with every prime divisor at least $7$ and $\Omega(n) \ne 1, 2$,
$S$ is $D$-extremal for $S(n)$ iff $S$ is $D$-extremal for $U(n)$. -/
theorem isDExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne {n : ℕ} (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) (h1 : ArithmeticFunction.cardFactors n ≠ 1)
    (h2 : ArithmeticFunction.cardFactors n ≠ 2) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S := by
  rcases eq_or_ne (ArithmeticFunction.cardFactors n) 0 with h0 | hne0
  · rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h0 with rfl | rfl
    · exact absurd rfl hsq.ne_zero
    · rw [(jacobiOneSet_eq_unitSet_iff_isSquare odd_one).mpr IsSquare.one]
  · exact isDExtremalSeq_jacobiOneSet_iff_unitSet hsq
      (fun hp ↦ h1 (ArithmeticFunction.cardFactors_apply_prime hp)) h7 (by omega)

/-- Exact classification of $D$-extremal sequences for $S(n)$ when $n$ is non-prime squarefree
with every prime divisor at least $7$ and $\Omega(n) = 2$. -/
theorem isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two {n : ℕ} (hsq : Squarefree n)
    (hnp : ¬ n.Prime) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    (hΩ : ArithmeticFunction.cardFactors n = 2) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S ∨
        ∃ x₁ x₂ : ZMod n, S = [x₁, x₂] ∧
          ((x₁ ∈ jacobiOneSet n ∧ -x₂ ∈ unitSet n \ jacobiOneSet n) ∨
            (x₁ ∈ unitSet n \ jacobiOneSet n ∧ -x₂ ∈ jacobiOneSet n)) := by
  refine ⟨fun hS ↦ isDExtremalSeq_jacobiOneSet_of_cardFactors_eq_two hsq h7 hS hΩ, ?_⟩
  rintro (hU | ⟨x₁, x₂, rfl, hcos⟩)
  · exact hU.of_subset_of_weightedDavenportConst_eq (jacobiOneSet_subset_unitSet n)
      ((weightedDavenportConst_jacobiOneSet hnp hsq h7).trans
        (weightedDavenportConst_unitSet (squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7)).symm)
  · refine AddCommMonoid.isDExtremalSeq_iff.mpr
      ⟨by rw [weightedDavenportConst_jacobiOneSet hnp hsq h7, hΩ]; rfl, ?_⟩
    exact (not_hasWeightedZeroSumSubseq_jacobiOneSet_pair_iff_opposite
      (hcos.elim (fun h ↦ (mem_jacobiOneSet_iff.mp h.1).1) (fun h ↦ h.1.1))
      (neg_mem_unitSet_iff.mp (hcos.elim (fun h ↦ h.2.1)
        (fun h ↦ (mem_jacobiOneSet_iff.mp h.2).1)))).mpr hcos

private lemma neg_mem_jacobiOneSet_iff_of_mod_four_eq_one {n : ℕ} (hn : Odd n)
    (hn4 : n % 4 = 1) {x : ZMod n} : -x ∈ jacobiOneSet n ↔ x ∈ jacobiOneSet n :=
  have hm1 := (neg_one_mem_jacobiOneSet_iff hn).mpr hn4
  ⟨fun h ↦ by simpa using mul_mem_jacobiOneSet hm1 h,
    fun h ↦ by simpa using mul_mem_jacobiOneSet hm1 h⟩

private lemma neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_one {n : ℕ} (hn : Odd n)
    (hn4 : n % 4 = 1) {x : ZMod n} :
    -x ∈ unitSet n \ jacobiOneSet n ↔ x ∈ unitSet n \ jacobiOneSet n := by
  rw [Set.mem_sdiff, Set.mem_sdiff, neg_mem_unitSet_iff,
    neg_mem_jacobiOneSet_iff_of_mod_four_eq_one hn hn4]

private lemma neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_three {n : ℕ} (hn : Odd n)
    (hn4 : n % 4 = 3) {x : ZMod n} :
    -x ∈ unitSet n \ jacobiOneSet n ↔ x ∈ jacobiOneSet n := by
  have hm1 : (-1 : ZMod n) ∈ unitSet n \ jacobiOneSet n :=
    ⟨neg_one_mem_unitSet n, fun h ↦ by have := (neg_one_mem_jacobiOneSet_iff hn).mp h; omega⟩
  refine ⟨fun h ↦ by simpa using mul_mem_jacobiOneSet_of_notMem hm1.1 h.1 hm1.2 h.2, fun h ↦ ?_⟩
  obtain ⟨hx_u, hx_j⟩ := mem_jacobiOneSet_iff.mp h
  refine ⟨neg_mem_unitSet_iff.mpr hx_u, fun hneg ↦ ?_⟩
  have h1 := (mem_jacobiOneSet_iff.mp hneg).2
  rw [show -x = (-1 : ZMod n) * x by ring, jacobiSym_mul,
    jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hm1.1 hm1.2, hx_j] at h1
  norm_num at h1

/-- When $\Omega(n) = 2$ and $n \equiv 1 \pmod 4$, $D$-extremality for $S(n)$ admits the
permutation characterization $S \sim [x_1, x_2]$ with $x_1 \in S(n)$ and $-x_2 \in U(n) \setminus
S(n)$. -/
theorem isDExtremalSeq_jacobiOneSet_iff_perm_of_cardFactors_eq_two_of_mod_four_eq_one {n : ℕ}
    (hsq : Squarefree n) (hnp : ¬ n.Prime) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    (hΩ : ArithmeticFunction.cardFactors n = 2) (hn4 : n % 4 = 1) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S ∨
        ∃ x₁ x₂ : ZMod n, S.Perm [x₁, x₂] ∧
          x₁ ∈ jacobiOneSet n ∧ -x₂ ∈ unitSet n \ jacobiOneSet n := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  rw [isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two hsq hnp h7 hΩ]
  refine or_congr_right ⟨?_, fun ⟨x₁, x₂, hp, hx₁, hx₂⟩ ↦ ?_⟩
  · rintro ⟨x₁, x₂, rfl, ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩⟩
    · exact ⟨x₁, x₂, .refl _, hx₁, hx₂⟩
    · exact ⟨x₂, x₁, List.Perm.swap x₂ x₁ [],
        (neg_mem_jacobiOneSet_iff_of_mod_four_eq_one hn hn4).mp hx₂,
        (neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_one hn hn4).mpr hx₁⟩
  · rcases List.perm_pair.mp hp with h | h
    · exact ⟨x₁, x₂, h, Or.inl ⟨hx₁, hx₂⟩⟩
    · exact ⟨x₂, x₁, h, Or.inr
        ⟨(neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_one hn hn4).mp hx₂,
         (neg_mem_jacobiOneSet_iff_of_mod_four_eq_one hn hn4).mpr hx₁⟩⟩

/-- When $\Omega(n) = 2$ and $n \equiv 3 \pmod 4$, $D$-extremality for $S(n)$ means $D$-extremality
for $U(n)$ or a same-coset pair $[x_1, x_2]$ in $S(n)$ or $U(n) \setminus S(n)$. -/
theorem isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two_of_mod_four_eq_three {n : ℕ}
    (hsq : Squarefree n) (hnp : ¬ n.Prime) (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p)
    (hΩ : ArithmeticFunction.cardFactors n = 2) (hn4 : n % 4 = 3) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S ∨
        ∃ x₁ x₂ : ZMod n, S = [x₁, x₂] ∧
          ((x₁ ∈ jacobiOneSet n ∧ x₂ ∈ jacobiOneSet n) ∨
            (x₁ ∈ unitSet n \ jacobiOneSet n ∧ x₂ ∈ unitSet n \ jacobiOneSet n)) := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  rw [isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two hsq hnp h7 hΩ]
  refine or_congr_right (exists_congr fun x₁ ↦ exists_congr fun x₂ ↦ and_congr_right fun _ ↦ ?_)
  have h1 := neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_three hn hn4 (x := x₂)
  have h2 := neg_mem_sdiff_jacobiOneSet_iff_of_mod_four_eq_three hn hn4 (x := -x₂)
  rw [neg_neg] at h2; rw [h1, ← h2]

/-- Explicit counterexample at $n = 91 = 7 \cdot 13 \equiv 3 \pmod 4$: $[-1, -1]$ is $D$-extremal
for $S(91)$ yet neither $D$-extremal for $U(91)$ nor a permutation of $(x_1, x_2)$ with
$x_1 \in S(91)$ and $-x_2 \in U(91) \setminus S(91)$. -/
theorem isDExtremalSeq_jacobiOneSet_ninetyOne_counterexample :
    Squarefree 91 ∧ ¬ Nat.Prime 91 ∧ (∀ p : ℕ, p.Prime → p ∣ 91 → 7 ≤ p) ∧
      ArithmeticFunction.cardFactors 91 = 2 ∧
      AddCommMonoid.IsDExtremalSeq (jacobiOneSet 91) ([-1, -1] : List (ZMod 91)) ∧
      ¬ AddCommMonoid.IsDExtremalSeq (unitSet 91) ([-1, -1] : List (ZMod 91)) ∧
      ¬ ∃ x₁ x₂ : ZMod 91, ([-1, -1] : List (ZMod 91)).Perm [x₁, x₂] ∧
        x₁ ∈ jacobiOneSet 91 ∧ -x₂ ∈ unitSet 91 \ jacobiOneSet 91 := by
  have hsq : Squarefree 91 := by
    rw [show (91 : ℕ) = 7 * 13 by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 7 13)).mpr
      ⟨(by decide : Nat.Prime 7).squarefree, (by decide : Nat.Prime 13).squarefree⟩
  have hnp : ¬ Nat.Prime 91 := by decide
  have h7 : ∀ p : ℕ, p.Prime → p ∣ 91 → 7 ≤ p := fun p hp hdvd ↦ by
    rcases hp.dvd_mul.mp (show p ∣ 7 * 13 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h]; decide
  have hΩ : ArithmeticFunction.cardFactors 91 = 2 := by
    rw [show (91 : ℕ) = 7 * 13 by norm_num,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide)]
  have hm1 : (-1 : ZMod 91) ∈ unitSet 91 \ jacobiOneSet 91 := ⟨neg_one_mem_unitSet 91,
    fun h ↦ by have := (neg_one_mem_jacobiOneSet_iff ⟨45, by norm_num⟩).mp h; omega⟩
  refine ⟨hsq, hnp, h7, hΩ,
    (isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two_of_mod_four_eq_three
      hsq hnp h7 hΩ rfl).mpr (Or.inr ⟨-1, -1, rfl, Or.inr ⟨hm1, hm1⟩⟩),
    fun h ↦ (AddCommMonoid.isDExtremalSeq_iff.mp h).2
      (AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mpr
        ⟨1, one_mem_unitSet 91, -1, neg_one_mem_unitSet 91,
          by simp⟩).hasWeightedZeroSumSubseq, ?_⟩
  rintro ⟨x₁, x₂, hperm, hx₁, -⟩
  have hx₁_mem : x₁ ∈ ([-1, -1] : List (ZMod 91)) := hperm.symm.mem_iff.mp List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx₁_mem
  exact hm1.2 (hx₁_mem ▸ hx₁)

/-- Opposite-coset characterization of $D$-extremal sequences for $S(p)$ modulo an odd prime $p$. -/
theorem isDExtremalSeq_jacobiOneSet_prime_iff_opposite {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ jacobiOneSet p ∧ -x₂ ∈ unitSet p \ jacobiOneSet p) ∨
          (x₁ ∈ unitSet p \ jacobiOneSet p ∧ -x₂ ∈ jacobiOneSet p)) := by
  rw [jacobiOneSet_prime_eq_unitSquareSet hp,
    isDExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd, quadNonresidueSet_def]

/-- Opposite-coset characterization of $C$-extremal sequences for $S(p)$ modulo an odd prime $p$. -/
theorem isCExtremalSeq_jacobiOneSet_prime_iff_opposite {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (jacobiOneSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ jacobiOneSet p ∧ -x₂ ∈ unitSet p \ jacobiOneSet p) ∨
          (x₁ ∈ unitSet p \ jacobiOneSet p ∧ -x₂ ∈ jacobiOneSet p)) := by
  rw [jacobiOneSet_prime_eq_unitSquareSet hp,
    isCExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd, quadNonresidueSet_def]

/-- Explicit prime counterexample at $p = 7 \equiv 3 \pmod 4$: $[3, 3]$ is both $D$-extremal and
$C$-extremal for $S(7) = Q_7$, yet admits no permutation beginning with an element of $S(7)$. -/
theorem isDExtremalSeq_jacobiOneSet_seven_counterexample :
    AddCommMonoid.IsDExtremalSeq (jacobiOneSet 7) ([3, 3] : List (ZMod 7)) ∧
      AddCommMonoid.IsCExtremalSeq (jacobiOneSet 7) ([3, 3] : List (ZMod 7)) ∧
      ¬ ∃ y₁ ∈ jacobiOneSet 7, ∃ y₂ : ZMod 7, ([3, 3] : List (ZMod 7)).Perm [y₁, y₂] := by
  rw [jacobiOneSet_prime_eq_unitSquareSet (by decide : Nat.Prime 7)]
  exact isDExtremalSeq_unitSquareSet_seven_three_three

/-! ### 4. $C$-extremal sequences for $S(n)$ -/

/-- For non-prime squarefree $n$ with every prime divisor at least $7$, $S$ is $C$-extremal for
$S(n)$ iff $S$ is $C$-extremal for $U(n)$. -/
theorem isCExtremalSeq_jacobiOneSet_iff_unitSet {n : ℕ} (hsq : Squarefree n) (hnp : ¬ n.Prime)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsCExtremalSeq (unitSet n) S := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.pos.ne') with rfl | hn1
  · rw [(jacobiOneSet_eq_unitSet_iff_isSquare odd_one).mpr IsSquare.one]
  · have : NeZero n := ⟨hn.pos.ne'⟩; have hΩ2 := two_le_cardFactors_of_nonprime hsq hnp hn1
    refine ⟨fun hS ↦ ?_, fun hU ↦ hU.of_subset_of_weightedConsecZeroSumConst_eq
      (jacobiOneSet_subset_unitSet n) ((weightedConsecZeroSumConst_jacobiOneSet hnp hsq h7).trans
        (weightedConsecZeroSumConst_unitSet hn).symm)⟩
    obtain ⟨hlen, hnot⟩ := AddCommMonoid.isCExtremalSeq_iff.mp hS
    rw [weightedConsecZeroSumConst_jacobiOneSet hnp hsq h7] at hlen
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · have h2pow : 2 ^ 2 ≤ 2 ^ ArithmeticFunction.cardFactors n :=
        Nat.pow_le_pow_right (by decide) hΩ2
      exact False.elim (hnot (isWeightedZeroSumSeq_jacobiOneSet_of_forall_two_coprime_of_three_le
        hsq hn1 h7 (by omega) (fun h0 ↦ hnot (AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem
          (jacobiOneSet_nonempty n) h0)) hcop).hasWeightedZeroSumInfix)
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
      let πm := ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      let r := 2 ^ ArithmeticFunction.cardFactors (n / p)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      have hpow_eq : 2 ^ ArithmeticFunction.cardFactors n = r + r := by
        dsimp only [r]; rw [← hdiv]; ring
      have hSlen : S.length = (r - 1) + 1 + (r - 1) := by omega
      let S₁ := S.take (r - 1); let y := S[r - 1]'(by omega); let S₂ := S.drop r
      have hS_eq : S = S₁ ++ [y] ++ S₂ := by
        have h1 : S.take ((r - 1) + 1) = S₁ ++ [y] := by simp [S₁, y]
        rw [show (r - 1) + 1 = r by omega] at h1; rw [← h1]; exact (List.take_append_drop r S).symm
      have hS₁_len : S₁.length = r - 1 := by simp [S₁, hSlen]
      have hS₂_len : S₂.length = r - 1 := by simp only [S₂, List.length_drop, hSlen]; omega
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      have hf_eq : (S.filter b).length =
          (S₁.filter b).length + (if b y then 1 else 0) + (S₂.filter b).length := by
        conv_lhs => rw [hS_eq]
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
        cases hby : b y <;> simp [List.filter, hby]
      have hf_bound : (S₁.filter b).length + (if b y then 1 else 0) + (S₂.filter b).length ≤ 1 :=
        hf_eq ▸ hflen
      have hy : ¬ ((p : ZMod n) ∣ y) := fun hy_dvd ↦ by
        have hby : b y = false :=
          decide_eq_false (not_not.mpr ((ZMod.natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy_dvd))
        by_cases hS₁0 : (S₁.filter b).length = 0
        · refine hnot (hasWeightedZeroSumInfix_of_filter_eq_zero hn hsq hp hdvd (B := S₁ ++ [y])
            ⟨[], S₂, by simpa [List.append_assoc] using hS_eq.symm⟩ (by simp [hS₁_len]; omega) ?_)
          change ((S₁ ++ [y]).filter b).length = 0
          rw [List.filter_append, List.filter_cons_of_neg (by simp [hby]), List.filter_nil,
            List.append_nil]; exact hS₁0
        · refine hnot (hasWeightedZeroSumInfix_of_filter_eq_zero hn hsq hp hdvd (B := [y] ++ S₂)
            ⟨S₁, [], by simp [List.append_assoc, hS_eq]⟩ (by simp [hS₂_len]; omega) ?_)
          change (([y] ++ S₂).filter b).length = 0
          rw [List.singleton_append, List.filter_cons_of_neg (by simp [hby])]
          simp [hby] at hf_bound; omega
      have hby_true : b y = true :=
        decide_eq_true (mt (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd y).mpr hy)
      simp only [hby_true, ↓reduceIte] at hf_bound
      have hS₁_dvd : ∀ x ∈ S₁, (p : ZMod n) ∣ x :=
        dvd_of_filter_castHom_length_eq_zero hdvd (show (S₁.filter b).length = 0 by omega)
      have hS₂_dvd : ∀ x ∈ S₂, (p : ZMod n) ∣ x :=
        dvd_of_filter_castHom_length_eq_zero hdvd (show (S₂.filter b).length = 0 by omega)
      exact isCExtremalSeq_unitSet_of_coprime_div hn hp hdvd (coprime_div_of_squarefree hsq hdvd)
        hS_eq hy hS₁_dvd hS₂_dvd
        (AddCommMonoid.isCExtremalSeq_iff.mpr
          ⟨by rw [weightedConsecZeroSumConst_unitSet hm_odd, List.length_map, hS₁_len]; omega,
            fun hinf ↦ hnot ((hasWeightedZeroSumInfix_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd
              hS₁_dvd hinf).infix ⟨[], [y] ++ S₂, by simpa [List.append_assoc] using hS_eq.symm⟩)⟩)
        (AddCommMonoid.isCExtremalSeq_iff.mpr
          ⟨by rw [weightedConsecZeroSumConst_unitSet hm_odd, List.length_map, hS₂_len]; omega,
            fun hinf ↦ hnot ((hasWeightedZeroSumInfix_jacobiOneSet_of_dvd_castHom hn hsq hp hdvd
              hS₂_dvd hinf).infix ⟨S₁ ++ [y], [], by simpa [List.append_assoc] using hS_eq.symm⟩)⟩)

/-- For squarefree $n$ with every prime divisor at least $7$ and $\Omega(n) \ne 1$, $S$ is
$C$-extremal for $S(n)$ iff $S$ is $C$-extremal for $U(n)$. -/
theorem isCExtremalSeq_jacobiOneSet_iff_unitSet_of_cardFactors_ne_one {n : ℕ} (hsq : Squarefree n)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p) (h1 : ArithmeticFunction.cardFactors n ≠ 1)
    {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (jacobiOneSet n) S ↔
      AddCommMonoid.IsCExtremalSeq (unitSet n) S :=
  isCExtremalSeq_jacobiOneSet_iff_unitSet hsq
    (fun hp ↦ h1 (ArithmeticFunction.cardFactors_apply_prime hp)) h7

end Papers.arxiv_2201_00127
