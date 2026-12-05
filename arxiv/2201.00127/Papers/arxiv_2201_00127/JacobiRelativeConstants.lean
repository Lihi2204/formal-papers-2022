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
public import Papers.arxiv_2201_00127.JacobiOne
public import Papers.arxiv_2201_00127.JacobiWeights

/-!
# Jacobi-Relative Zero-Sum Criteria and Constants for $L(n; p')$

Prime-relative zero-sum sufficiency criteria (repaired Lemma 5.6) and exact evaluations of the
$L(n; p')$-weighted Davenport constant $D_{L(n; p')}(n) = \Omega(n) + 1$ and consecutive zero-sum
constant $C_{L(n; p')}(n) = 2^{\Omega(n)}$ for squarefree integers $n$ whose prime divisors are
all at least $7$ and $\Omega(n) \ne 2$, following Mondal, Paul, and Paul (`arXiv:2201.00127`).

## Main declarations

* `squarefree_cardFactors_eq_two_iff_exists_mul_primes`: characterization of squarefree integers
  with $\Omega(n) = 2$ as products of two distinct primes.
* `hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime`,
  `hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_dvd_prime`,
  `hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero`: coprime-prime-divisor lifting of
  $S(n / p)$-weighted zero-sum subsequences and infixes to $L(n; p')$.
* `exists_two_units_map_other_zero`: zero-locus isolation modulo $n / p'$ when at least two
  entries project to $U(n / p')$ and every prime divisor of $n / p'$ is coprime to at most two
  entries.
* `isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime`: repaired prime-relative
  zero-sum criterion (requiring $p \ge 7$ in the second disjunct).
* `isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime`: zero-sum subsequence and infix
  dichotomy when every prime divisor of $n$ is coprime to at least two entries of a zero-free
  sequence $S$.
* `weightedDavenportConst_jacobiEqPrimeSet`, `weightedConsecZeroSumConst_jacobiEqPrimeSet`:
  exact evaluations $D_{L(n; p')}(n) = \Omega(n) + 1$ and $C_{L(n; p')}(n) = 2^{\Omega(n)}$ for
  squarefree $n$ with prime divisors at least $7$ and $\Omega(n) \ne 2$.

## Source correspondence

Section 5 of `main.tex` (`arXiv:2201.00127`):
*  (Lemma 5.6, repaired with $p \ge 7$) —
  `isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime`.
*  (Theorem 5.8) — `weightedDavenportConst_jacobiEqPrimeSet`,
  `weightedConsecZeroSumConst_jacobiEqPrimeSet`.

## Formalization Notes

* **Lemma 5.6**: The second disjunct requires $p \ge 7$ (see
  `README.md#formalization-notes`);
  `isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime` formalizes the
  repaired statement with $7 \le p$.
-/

public section

namespace Papers.arxiv_2201_00127

open ZMod AddCommMonoid
open scoped List

/-! ### 1. Counting, divisibility, and lifting helpers -/

private lemma card_filter_fin_map {α β : Type*} (f : α → β) (S : List α) (P : β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (S.map f).length ↦ P (S.map f)[i]).card =
      (Finset.univ.filter fun j : Fin S.length ↦ P (f S[j])).card :=
  Finset.card_bij (fun i _ ↦ i.cast (List.length_map f)) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j hj ↦ ⟨j.cast (List.length_map f).symm, by simpa using hj, rfl⟩)

private lemma card_filter_fin_getElem_eq_length_filter {α : Type*} (P : α → Prop)
    [DecidablePred P] :
    ∀ S : List α,
      (Finset.univ.filter fun i : Fin S.length ↦ P S[i]).card =
        (S.filter (fun x ↦ decide (P x))).length
  | [] => by simp
  | x :: S => by
    let s := Finset.univ.filter fun i : Fin (x :: S).length ↦ P (x :: S)[i]
    let t := Finset.univ.filter fun j : Fin S.length ↦ P S[j]
    have herase : (s.erase 0).card = t.card :=
      Finset.card_bij (fun i hi ↦ i.pred (Finset.mem_erase.mp hi).1)
        (fun i hi ↦ by
          obtain ⟨hi0, his⟩ := Finset.mem_erase.mp hi
          obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; simpa [s, t] using his)
        (fun _ _ _ _ heq ↦ Fin.pred_inj.mp heq) fun j hj ↦
          ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, by simpa [s, t] using hj⟩,
            Fin.pred_succ j⟩
    have iht : t.card = (S.filter (fun y ↦ decide (P y))).length := by
      convert card_filter_fin_getElem_eq_length_filter P S
    change s.card = ((x :: S).filter (fun y ↦ decide (P y))).length
    by_cases hx : P x
    · have hscard : s.card = t.card + 1 := by
        rw [← herase, Finset.card_erase_add_one (by simp [s, hx])]
      rw [hscard, iht]; simp [hx]
    · have hscard : s.card = t.card := by
        rw [← herase, Finset.erase_eq_of_notMem (by simp [s, hx])]
      rw [hscard, iht]; simp [hx]

private lemma length_eq_length_filter_add {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.length = (L.filter p).length + (L.filter (fun x ↦ !p x)).length
  | [] => rfl
  | x :: L => by
    have ih := length_eq_length_filter_add p L; cases h : p x <;> simp [h, ih] <;> omega

private lemma coprime_div_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hdvd : d ∣ n) :
    d.Coprime (n / d) :=
  (Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hdvd).symm ▸ hsq)).symm

private lemma filter_castHom_ne_zero_eq_filter_coprime {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hdvd : p ∣ n) (S : List (ZMod n)) :
    (Finset.univ.filter fun i : Fin S.length ↦ ZMod.castHom hdvd (ZMod p) S[i] ≠ 0) =
      Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    val_coprime_prime_iff_castHom_ne_zero hp hdvd]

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

private lemma exists_castHom_ne_zero_le_one_of_not_forall_coprime {n : ℕ} [NeZero n]
    {S : List (ZMod n)}
    (hnot : ¬ ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n,
      (S.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length ≤ 1 := by
  push Not at hnot
  obtain ⟨p, hp, hdvd, hlt⟩ := hnot
  refine ⟨p, hp, hdvd, ?_⟩
  rw [← card_filter_fin_getElem_eq_length_filter, filter_castHom_ne_zero_eq_filter_coprime hp hdvd]
  omega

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

/-- Lifting an $S(n / p)$-weighted zero-sum subsequence across a prime divisor $p \mid n$ of an
odd squarefree integer $n$ to an $L(n; p')$-weighted zero-sum subsequence. -/
theorem hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime {n p' p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) (hp : p.Prime) (hdvd : p ∣ n)
    {T : List (ZMod n)} (hTdvd : ∀ x ∈ T, (p : ZMod n) ∣ x)
    (hT' : AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet (n / p))
      (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') T :=
  ZMod.hasWeightedZeroSumSubseq_of_dvd_div_of_coprime hdvd
    (coprime_div_of_squarefree hsq hdvd) hTdvd
    (jacobiOneSet_subset_image_jacobiEqPrimeSet hn hp' hdvd' hp hdvd
      (coprime_div_of_squarefree hsq hdvd).symm) hT'

/-- Lifting an $S(n / p)$-weighted zero-sum infix across a prime divisor $p \mid n$ of an odd
squarefree integer $n$ to an $L(n; p')$-weighted zero-sum infix. -/
theorem hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_dvd_prime {n p' p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) (hp : p.Prime) (hdvd : p ∣ n)
    {T : List (ZMod n)} (hTdvd : ∀ x ∈ T, (p : ZMod n) ∣ x)
    (hT' : AddCommMonoid.HasWeightedZeroSumInfix (jacobiOneSet (n / p))
      (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') T :=
  ZMod.hasWeightedZeroSumInfix_of_dvd_div_of_coprime hdvd
    (coprime_div_of_squarefree hsq hdvd) hTdvd
    (jacobiOneSet_subset_image_jacobiEqPrimeSet hn hp' hdvd' hp hdvd
      (coprime_div_of_squarefree hsq hdvd).symm) hT'

/-- If an infix $B$ of $S$ of length at least $2^{\Omega(n / p)}$ has all entries divisible by a
prime divisor $p \mid n$, then $S$ admits an $L(n; p')$-weighted zero-sum infix. -/
theorem hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero {n p' p : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) (hp : p.Prime) (hdvd : p ∣ n)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) (hnp : ¬ (n / p).Prime) {S B : List (ZMod n)}
    (hBinf : B <:+: S) (hBlen : 2 ^ ArithmeticFunction.cardFactors (n / p) ≤ B.length)
    (hB0 : (B.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length = 0) :
    AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S := by
  have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
  have hm_sq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
  have hm_7 : ∀ q : ℕ, q.Prime → q ∣ n / p → 7 ≤ q := fun q hq hqm ↦
    h7 q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hdvd))
  have hBdvd : ∀ x ∈ B, (p : ZMod n) ∣ x :=
    dvd_of_filter_castHom_length_eq_zero hdvd hB0
  have hB' : AddCommMonoid.HasWeightedZeroSumInfix (jacobiOneSet (n / p))
      (B.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) :=
    AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
      (jacobiOneSet_nonempty (n / p))
      (by rw [weightedConsecZeroSumConst_jacobiOneSet hnp hm_sq hm_7, List.length_map]; exact hBlen)
  exact (hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_dvd_prime hn hsq hp' hdvd' hp hdvd
    hBdvd hB').infix hBinf

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_of_dvd_other {n p' : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) {T : List (ZMod n)} (hT2 : 2 ≤ T.length)
    (hT0 : ∀ x ∈ T, x ≠ 0)
    (hTdvd : ∀ x ∈ T, ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) x = 0) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') T := by
  have hm := Nat.div_dvd_of_dvd hdvd'
  have hcop : (n / p').Coprime p' := (coprime_div_of_squarefree hsq hdvd').symm
  have hp'_odd : Odd p' := hn.of_dvd_nat hdvd'
  have : Fact p'.Prime := ⟨hp'⟩
  have hTp'_ne : ∀ y ∈ T.map (ZMod.castHom hdvd' (ZMod p')), y ≠ 0 := by
    intro y hy
    obtain ⟨x, hxT, rfl⟩ := List.mem_map.mp hy
    intro h0
    have hx_zero : x = 0 := by
      let e := (ZMod.ringEquivCongr (Nat.div_mul_cancel hdvd').symm).trans
        (ZMod.chineseRemainder hcop)
      apply e.injective
      rw [map_zero]
      exact Prod.ext
        (by
          have h1 := RingHom.congr_fun (RingHom.ext_zmod
            ((RingHom.fst _ _).comp e.toRingHom) (ZMod.castHom hm (ZMod (n / p')))) x
          simpa using h1.trans (hTdvd x hxT))
        (by
          have h2 := RingHom.congr_fun (RingHom.ext_zmod
            ((RingHom.snd _ _).comp e.toRingHom) (ZMod.castHom hdvd' (ZMod p'))) x
          simpa using h2.trans h0)
    exact hT0 x hxT hx_zero
  have hcard : (Finset.univ.filter fun i : Fin (T.map (ZMod.castHom hdvd' (ZMod p'))).length ↦
      (T.map (ZMod.castHom hdvd' (ZMod p')))[i] ≠ 0).card ≠ 1 := by
    rw [Finset.filter_true_of_mem fun i _ ↦ hTp'_ne _ (List.getElem_mem i.2), Finset.card_univ,
      Fintype.card_fin, List.length_map]
    omega
  have hTne : T.map (ZMod.castHom hdvd' (ZMod p')) ≠ [] := by
    simp [List.ne_nil_of_length_pos (by omega : 0 < T.length)]
  have hTwzs_p' := (isWeightedZeroSumSeq_unitSet_prime_iff_card_filter hp' hp'_odd hTne).mpr hcard
  exact ZMod.isWeightedZeroSumSeq_of_dvd_of_coprime (Nat.div_mul_cancel hdvd').symm hcop
    (fun x hx ↦ (ZMod.natCast_dvd_iff_castHom_eq_zero hm x).mpr (hTdvd x hx))
    (unitSet_subset_image_jacobiEqPrimeSet hn hp' hdvd' (coprime_div_of_squarefree hsq hdvd'))
    hTwzs_p'

/-- If at least two entries of $S$ project to $U(n / p')$ while every prime divisor of $n / p'$
is coprime to at most two entries of $S$, then all remaining entries vanish modulo $n / p'$. -/
theorem exists_two_units_map_other_zero {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hdvd' : p' ∣ n) {S : List (ZMod n)}
    (hcop' : ∀ q : ℕ, q.Prime → q ∣ n / p' →
      (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime q).card ≤ 2)
    (hunits : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[i] ∈ unitSet (n / p')).card) :
    ∃ i₁ i₂ : Fin S.length, i₁ ≠ i₂ ∧
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[i₁] ∈ unitSet (n / p') ∧
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[i₂] ∈ unitSet (n / p') ∧
      ∀ j : Fin S.length, j ≠ i₁ → j ≠ i₂ →
        ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[j] = 0 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  let m := n / p'
  have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd'
  have hm_odd : Odd m := hn.of_dvd_nat hm
  have hm_sq : Squarefree m := hsq.squarefree_of_dvd hm
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  let πm := ZMod.castHom hm (ZMod m)
  change 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ πm S[i] ∈ unitSet m).card at hunits
  obtain ⟨i₁, hi₁, i₂, hi₂, h₁₂⟩ := Finset.one_lt_card.mp (by omega :
    1 < (Finset.univ.filter fun i : Fin S.length ↦ πm S[i] ∈ unitSet m).card)
  refine ⟨i₁, i₂, h₁₂, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2,
    fun j hj₁ hj₂ ↦ ?_⟩
  refine eq_zero_of_squarefree_of_forall_prime_not_coprime hm_sq fun q hq hqm hqcop ↦ ?_
  have hmem_q : ∀ i : Fin S.length, πm S[i] ∈ unitSet m →
      i ∈ Finset.univ.filter fun k : Fin S.length ↦ S[k].val.Coprime q := fun i hi ↦ by
    rw [← filter_castHom_ne_zero_eq_filter_coprime hq (dvd_trans hqm hm)]
    have h1 := (mem_unitSet_iff_forall_prime_dvd hm_odd.pos).mp hi q hq hqm
    have hcomp : ZMod.castHom hqm (ZMod q) (πm S[i]) =
        ZMod.castHom (dvd_trans hqm hm) (ZMod q) S[i] := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcomp ▸ h1⟩
  have hj_cop : S[j].val.Coprime q := by
    rw [val_coprime_prime_iff_castHom_ne_zero hq (dvd_trans hqm hm)]
    have hcomp : ZMod.castHom hqm (ZMod q) (πm S[j]) =
        ZMod.castHom (dvd_trans hqm hm) (ZMod q) S[j] := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    exact hcomp ▸ (val_coprime_prime_iff_castHom_ne_zero hq hqm (πm S[j])).mp hqcop
  have hsub3 : ({i₁, i₂, j} : Finset (Fin S.length)) ⊆
      Finset.univ.filter fun k : Fin S.length ↦ S[k].val.Coprime q := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact hmem_q i₁ (Finset.mem_filter.mp hi₁).2
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact hmem_q i₂ (Finset.mem_filter.mp hi₂).2
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_cop⟩
  have hcard3 : ({i₁, i₂, j} : Finset (Fin S.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, hj₁.symm]), Finset.card_pair hj₂.symm]
  have hle2 := hcop' q hq hqm
  have := Finset.card_le_card hsub3
  omega

private lemma exists_subseq_and_infix_of_two_units_map {n p' : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) {S : List (ZMod n)}
    (hS0 : (0 : ZMod n) ∉ S)
    (hcop' : ∀ q : ℕ, q.Prime → q ∣ n / p' →
      (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime q).card ≤ 2)
    (hunits : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[i] ∈ unitSet (n / p')).card) :
    (4 ≤ S.length → AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') S) ∧
      (6 ≤ S.length → AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S) := by
  let m := n / p'
  let πm := ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod m)
  obtain ⟨i₁, i₂, h₁₂, hi₁, hi₂, hother⟩ :=
    exists_two_units_map_other_zero hn hsq hdvd' hcop' hunits
  refine ⟨fun hlen4 ↦ ?_, fun hlen6 ↦ ?_⟩
  · let T := S.filter (fun x ↦ decide (πm x = 0))
    have hTlen : 2 ≤ T.length := by
      have hsub : (Finset.univ \ ({i₁, i₂} : Finset (Fin S.length))) ⊆
          Finset.univ.filter fun j : Fin S.length ↦ πm S[j] = 0 := fun j hj ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hother j hj.2.1 hj.2.2⟩
      have hcard_sdiff : (Finset.univ \ ({i₁, i₂} : Finset (Fin S.length))).card =
          S.length - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair h₁₂]
      have hcf := card_filter_fin_getElem_eq_length_filter (fun x : ZMod n ↦ πm x = 0) S
      have := Finset.card_le_card hsub
      change _ = T.length at hcf
      omega
    exact AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨T, List.filter_sublist,
      isWeightedZeroSumSeq_jacobiEqPrimeSet_of_dvd_other hn hsq hp' hdvd' hTlen
        (fun x hx h0 ↦ hS0 (h0 ▸ List.filter_sublist.subset hx))
        fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2⟩
  · obtain ⟨a, b, hab_lt, hother_ab⟩ :
        ∃ a b : Fin S.length, a < b ∧ ∀ j : Fin S.length, j ≠ a → j ≠ b → πm S[j] = 0 := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact ⟨i₁, i₂, hlt, hother⟩
      · exact absurd rfl h₁₂
      · exact ⟨i₂, i₁, hgt, fun j hja hjb ↦ hother j hjb hja⟩
    let T₁ := S.take a.val
    let T₂ := (S.drop (a.val + 1)).take (b.val - a.val - 1)
    let T₃ := S.drop (b.val + 1)
    have hT₁_len : T₁.length = a.val := by simp [T₁]
    have hT₂_len : T₂.length = b.val - a.val - 1 := by simp [T₂]; omega
    have hT₃_len : T₃.length = S.length - b.val - 1 := by simp [T₃]; omega
    have hT₁_inf : T₁ <:+: S := (List.take_prefix a.val S).isInfix
    have hT₂_inf : T₂ <:+: S :=
      ((List.take_prefix (b.val - a.val - 1) (S.drop (a.val + 1))).isInfix).trans
        (List.drop_suffix (a.val + 1) S).isInfix
    have hT₃_inf : T₃ <:+: S := (List.drop_suffix (b.val + 1) S).isInfix
    have hT₁_dvd : ∀ x ∈ T₁, πm x = 0 := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hk_lt : k < a.val := by rw [hT₁_len] at hk; exact hk
      have hkS : k < S.length := Nat.lt_trans hk_lt a.isLt
      simpa [T₁, List.getElem_take] using hother_ab ⟨k, hkS⟩
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; simp at this; have := hab_lt; omega)
    have hT₂_dvd : ∀ x ∈ T₂, πm x = 0 := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hk_lt : k < b.val - a.val - 1 := by rw [hT₂_len] at hk; exact hk
      have idx_lt : a.val + 1 + k < S.length := by omega
      have hget : T₂[k]'hk = S[a.val + 1 + k]'idx_lt := by
        simp [T₂, List.getElem_take, List.getElem_drop]
      rw [hget]
      exact hother_ab ⟨a.val + 1 + k, idx_lt⟩
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    have hT₃_dvd : ∀ x ∈ T₃, πm x = 0 := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have idx_lt : b.val + 1 + k < S.length := by rw [hT₃_len] at hk; omega
      have hget : T₃[k]'hk = S[b.val + 1 + k]'idx_lt := by simp [T₃, List.getElem_drop]
      rw [hget]
      exact hother_ab ⟨b.val + 1 + k, idx_lt⟩
        (fun h ↦ by have := congrArg Fin.val h; simp at this; have := hab_lt; omega)
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    have hsum_len : T₁.length + T₂.length + T₃.length = S.length - 2 := by
      have : a.val < b.val := hab_lt; have : b.val < S.length := b.isLt; omega
    by_cases h1 : 2 ≤ T₁.length
    · exact AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨T₁, hT₁_inf,
        isWeightedZeroSumSeq_jacobiEqPrimeSet_of_dvd_other hn hsq hp' hdvd'
          h1 (fun x hx h0 ↦ hS0 (h0 ▸ hT₁_inf.sublist.subset hx)) hT₁_dvd⟩
    · by_cases h2 : 2 ≤ T₂.length
      · exact AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨T₂, hT₂_inf,
          isWeightedZeroSumSeq_jacobiEqPrimeSet_of_dvd_other hn hsq hp' hdvd'
            h2 (fun x hx h0 ↦ hS0 (h0 ▸ hT₂_inf.sublist.subset hx)) hT₂_dvd⟩
      · have h3 : 2 ≤ T₃.length := by omega
        exact AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨T₃, hT₃_inf,
          isWeightedZeroSumSeq_jacobiEqPrimeSet_of_dvd_other hn hsq hp' hdvd'
            h3 (fun x hx h0 ↦ hS0 (h0 ▸ hT₃_inf.sublist.subset hx)) hT₃_dvd⟩

/-! ### 2. Squarefree factorization characterizations and repaired Lemma 5.6 -/

/-- A squarefree natural number $n$ satisfies $\Omega(n) = 2$ if and only if $n = p q$ for two
distinct primes $p$ and $q$. -/
theorem squarefree_cardFactors_eq_two_iff_exists_mul_primes {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = 2 ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  rw [hsq.cardFactors_eq_card_primeFactors]
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hcard
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hprod : ∏ r ∈ n.primeFactors, r = n := by
      calc ∏ r ∈ n.primeFactors, r
          = ∏ r ∈ n.primeFactors, r ^ n.factorization r := Finset.prod_congr rfl fun r hr ↦ by
            rw [Nat.factorization_eq_one_of_squarefree hsq
              (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), pow_one]
        _ = n := (Nat.prod_primeFactors_pow_factorization hsq.ne_zero).symm
    rw [hset, Finset.prod_pair hpq] at hprod
    exact ⟨p, q, hp, hq, hpq, hprod.symm⟩
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hpq),
      Finset.card_singleton, Finset.card_singleton]

private lemma cardFactors_eq_one_of_dvd {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime)
    (hdvd : p ∣ n) (h1 : ArithmeticFunction.cardFactors n = 1) : n = p := by
  have hnp : n.Prime := (squarefree_cardFactors_eq_one_iff_prime hsq).mp h1
  exact ((Nat.prime_dvd_prime_iff_eq hp hnp).mp hdvd).symm

/-- Repaired prime-relative zero-sum criterion: let $n$ be odd and squarefree, $p' \mid n$ a
prime, and $S$ a sequence in $\mathbb{Z}/n\mathbb{Z}$ such that every prime divisor of $n$ is
coprime to at least two terms of $S$. If either at most one term of $f_{n \mid (n/p')}(S)$ lies
in $U(n / p')$, or some prime divisor $p \mid (n / p')$ with $p \ge 7$ is coprime to at least
three terms of $S$, then $S$ is an $L(n; p')$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime {n p' : ℕ}
    (hn : Odd n) (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card)
    (hcond :
      (Finset.univ.filter fun i : Fin (S.map
        (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')))).length ↦
        (S.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p'))))[i] ∈
          unitSet (n / p')).card ≤ 1 ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ n / p' ∧ 7 ≤ p ∧
        3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') S := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hp'_odd : Odd p' := hn.of_dvd_nat hdvd'
  let m := n / p'
  have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd'
  have hm_odd : Odd m := hn.of_dvd_nat hm
  have hm_sq : Squarefree m := hsq.squarefree_of_dvd hm
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  let πm := ZMod.castHom hm (ZMod m)
  let πp' := ZMod.castHom hdvd' (ZMod p')
  have h2_p' := hcop p' hp' hdvd'
  have hSne : S ≠ [] := by
    obtain ⟨i₀, -⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p').card)
    exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt)
  rw [isWeightedZeroSumSeq_jacobiEqPrimeSet_iff hn hsq hp' hdvd' (hm := hm)]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm_odd.pos.ne') with hm1 | hm1
    · rw [AddCommMonoid.isWeightedZeroSumSeq_iff_fin]
      refine ⟨by simp [hSne], fun _ ↦ 0, fun _ ↦ ?_, by simp⟩
      change (0 : ZMod m) ∈ jacobiOneSet m
      rw [zero_mem_jacobiOneSet_iff]; exact hm1.symm
    · have hcop_m : ∀ q : ℕ, q.Prime → q ∣ m →
          2 ≤ (Finset.univ.filter fun i : Fin (S.map πm).length ↦
            (S.map πm)[i].val.Coprime q).card := fun q hq hqm ↦ by
        rw [← filter_castHom_ne_zero_eq_filter_coprime hq hqm (S.map πm),
          card_filter_fin_map πm S (fun y ↦ ZMod.castHom hqm (ZMod q) y ≠ 0)]
        have hfilt : (Finset.univ.filter fun j : Fin S.length ↦
            ZMod.castHom hqm (ZMod q) (πm S[j]) ≠ 0) =
            Finset.univ.filter fun j : Fin S.length ↦ S[j].val.Coprime q := by
          rw [← filter_castHom_ne_zero_eq_filter_coprime hq (dvd_trans hqm hm)]
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact hfilt ▸ hcop q hq (dvd_trans hqm hm)
      rcases hcond with hunit | ⟨p, hp, hpm, hp7, hp3⟩
      · change (Finset.univ.filter fun i : Fin (S.map πm).length ↦
          (S.map πm)[i] ∈ unitSet m).card ≤ 1 at hunit
        exact isWeightedZeroSumSeq_jacobiOneSet_of_le_one_unit_of_one_lt hm_odd hm_sq hm1
          hcop_m hunit
      · have hp3_m : 3 ≤ (Finset.univ.filter fun i : Fin (S.map πm).length ↦
            (S.map πm)[i].val.Coprime p).card := by
          rw [← filter_castHom_ne_zero_eq_filter_coprime hp hpm (S.map πm),
            card_filter_fin_map πm S (fun y ↦ ZMod.castHom hpm (ZMod p) y ≠ 0)]
          have hfilt : (Finset.univ.filter fun j : Fin S.length ↦
              ZMod.castHom hpm (ZMod p) (πm S[j]) ≠ 0) =
              Finset.univ.filter fun j : Fin S.length ↦ S[j].val.Coprime p := by
            rw [← filter_castHom_ne_zero_eq_filter_coprime hp (dvd_trans hpm hm)]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          exact hfilt ▸ hp3
        exact isWeightedZeroSumSeq_jacobiOneSet_of_exists_prime_ge_seven hm_odd hm_sq hcop_m
          ⟨p, hp, hpm, hp7, hp3_m⟩
  · rw [isWeightedZeroSumSeq_unitSet_prime_iff_card_filter hp' hp'_odd (by simp [hSne])]
    rw [card_filter_fin_map πp' S (fun y ↦ y ≠ 0),
      filter_castHom_ne_zero_eq_filter_coprime hp' hdvd' S]
    have h2 := hcop p' hp' hdvd'
    omega

/-! ### 3. Zero-sum constants $D_{L(n; p')}(n)$ and $C_{L(n; p')}(n)$ when $\Omega(n) \ne 2$ -/

/-- Prime-relative zero-sum dichotomy when every prime divisor of $n$ is coprime to at least
two entries of a zero-free sequence $S$: if $|S| \ge 4$ then $S$ has an $L(n; p')$-weighted
zero-sum subsequence, and if $|S| \ge 6$ then $S$ has an $L(n; p')$-weighted zero-sum infix. -/
theorem isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime {n p' : ℕ}
    (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q)
    {S : List (ZMod n)} (hS0 : (0 : ZMod n) ∉ S)
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) :
    (4 ≤ S.length → AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') S) ∧
      (6 ≤ S.length → AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S) := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  let m := n / p'
  have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd'
  let πm := ZMod.castHom hm (ZMod m)
  by_cases h3 : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
      3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
  · obtain ⟨p, hp, hpm, hp3⟩ := h3
    have hwzs := isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime hn hsq hp'
      hdvd' hcop (Or.inr ⟨p, hp, hpm, h7 p hp (dvd_trans hpm hm), hp3⟩)
    exact ⟨fun _ ↦ hwzs.hasWeightedZeroSumSubseq, fun _ ↦ hwzs.hasWeightedZeroSumInfix⟩
  · push Not at h3
    have hcop' : ∀ q : ℕ, q.Prime → q ∣ m →
        (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime q).card ≤ 2 := fun q hq hqm ↦ by
      have := h3 q hq hqm; omega
    by_cases hunit : (Finset.univ.filter fun i : Fin (S.map πm).length ↦
        (S.map πm)[i] ∈ unitSet m).card ≤ 1
    · have hwzs := isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime hn hsq hp'
        hdvd' hcop (Or.inl hunit)
      exact ⟨fun _ ↦ hwzs.hasWeightedZeroSumSubseq, fun _ ↦ hwzs.hasWeightedZeroSumInfix⟩
    · rw [card_filter_fin_map πm S (fun y ↦ y ∈ unitSet m)] at hunit
      change ¬ (Finset.univ.filter fun j : Fin S.length ↦
        ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[j] ∈ unitSet (n / p')).card ≤ 1
        at hunit
      exact exists_subseq_and_infix_of_two_units_map hn hsq hp' hdvd' hS0 hcop' (by omega)

/-- Exact evaluation of $D_{L(n; p')}(n) = \Omega(n) + 1$ for squarefree $n$ whose prime divisors
are all at least $7$ and $\Omega(n) \ne 2$. -/
theorem weightedDavenportConst_jacobiEqPrimeSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiEqPrimeSet n p') =
      ArithmeticFunction.cardFactors n + 1 := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hΩ_pos : 0 < ArithmeticFunction.cardFactors n := by
    rw [hsq.cardFactors_eq_card_primeFactors]
    exact Finset.card_pos.mpr ⟨p', Nat.mem_primeFactors.mpr ⟨hp', hdvd', hn.pos.ne'⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hΩ_pos.ne') with hΩ1 | hΩ1
  · obtain rfl := cardFactors_eq_one_of_dvd hsq hp' hdvd' hΩ1.symm
    rw [jacobiEqPrimeSet_self n, weightedDavenportConst_unitSet hn]
  · have hΩ3 : 3 ≤ ArithmeticFunction.cardFactors n := by omega
    refine le_antisymm (AddCommMonoid.weightedDavenportConst_le_of_forall (by omega)
      fun S hSlen ↦ ?_) ?_
    swap
    · rw [← weightedDavenportConst_unitSet hn]
      exact AddCommMonoid.weightedDavenportConst_anti (jacobiEqPrimeSet_nonempty hdvd')
        (jacobiEqPrimeSet_subset_unitSet n p')
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem (jacobiEqPrimeSet_nonempty hdvd') h0
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · exact (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime hsq hp' hdvd' h7
        h0 hcop).1 (by omega)
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let T : List (ZMod n) := S.filter (fun x ↦ !b x)
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
      have hm_sq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
      have hm_np : ¬ (n / p).Prime := fun hmp ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hdiv; omega
      have hm_7 : ∀ q : ℕ, q.Prime → q ∣ n / p → 7 ≤ q := fun q hq hqm ↦
        h7 q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hdvd))
      have hT_len : ArithmeticFunction.cardFactors (n / p) + 1 ≤ T.length := by
        have hsum := length_eq_length_filter_add b S
        change S.length = (S.filter b).length + T.length at hsum
        change (S.filter b).length ≤ 1 at hflen; omega
      refine (hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime hn hsq hp' hdvd' hp hdvd
        (dvd_of_mem_filter_not_castHom hdvd S)
        (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
          (jacobiOneSet_nonempty (n / p)) (by
            rw [weightedDavenportConst_jacobiOneSet hm_np hm_sq hm_7, List.length_map]
            exact hT_len))).sublist List.filter_sublist

/-- Exact evaluation of $C_{L(n; p')}(n) = 2^{\Omega(n)}$ for squarefree $n$ whose prime divisors
are all at least $7$ and $\Omega(n) \ne 2$. -/
theorem weightedConsecZeroSumConst_jacobiEqPrimeSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiEqPrimeSet n p') =
      2 ^ ArithmeticFunction.cardFactors n := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hΩ_pos : 0 < ArithmeticFunction.cardFactors n := by
    rw [hsq.cardFactors_eq_card_primeFactors]
    exact Finset.card_pos.mpr ⟨p', Nat.mem_primeFactors.mpr ⟨hp', hdvd', hn.pos.ne'⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hΩ_pos.ne') with hΩ1 | hΩ1
  · obtain rfl := cardFactors_eq_one_of_dvd hsq hp' hdvd' hΩ1.symm
    rw [jacobiEqPrimeSet_self n, weightedConsecZeroSumConst_unitSet hn]
  · have hΩ3 : 3 ≤ ArithmeticFunction.cardFactors n := by omega
    refine le_antisymm (AddCommMonoid.weightedConsecZeroSumConst_le_of_forall
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) fun S hSlen ↦ ?_) ?_
    swap
    · rw [← weightedConsecZeroSumConst_unitSet hn]
      exact AddCommMonoid.weightedConsecZeroSumConst_anti (jacobiEqPrimeSet_nonempty hdvd')
        (jacobiEqPrimeSet_subset_unitSet n p')
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem (jacobiEqPrimeSet_nonempty hdvd') h0
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · have h2pow : 2 ^ 3 ≤ 2 ^ ArithmeticFunction.cardFactors n :=
        Nat.pow_le_pow_right (by decide) hΩ3
      exact (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime hsq hp' hdvd' h7
        h0 hcop).2 (by omega)
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hm_np : ¬ (n / p).Prime := fun hmp ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hdiv; omega
      let r := 2 ^ ArithmeticFunction.cardFactors (n / p)
      have hpow_eq : 2 ^ ArithmeticFunction.cardFactors n = r + r := by
        dsimp only [r]; rw [← hdiv]; ring
      let B₁ := S.take r
      let B₂ := S.drop r
      have hB₁_len : B₁.length = r := by simp [B₁]; omega
      have hB₂_len : B₂.length = r := by simp [B₂]; omega
      have hsum : (B₁.filter b).length + (B₂.filter b).length ≤ 1 := by
        have h1 : S = B₁ ++ B₂ := (List.take_append_drop r S).symm
        have h2 : (S.filter b).length = (B₁.filter b).length + (B₂.filter b).length := by
          conv_lhs => rw [h1]
          rw [List.filter_append, List.length_append]
        change (S.filter b).length ≤ 1 at hflen; omega
      by_cases hB₁0 : (B₁.filter b).length = 0
      · exact hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero hn hsq hp' hdvd' hp hdvd
          h7 hm_np (List.take_prefix r S).isInfix (by rw [hB₁_len]) hB₁0
      · have hB₂0 : (B₂.filter b).length = 0 := by omega
        exact hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero hn hsq hp' hdvd' hp hdvd
          h7 hm_np (List.drop_suffix r S).isInfix (by rw [hB₂_len]) hB₂0

end Papers.arxiv_2201_00127
