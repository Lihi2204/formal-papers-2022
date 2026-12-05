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
public import Papers.arxiv_2201_00127.JacobiRelativeConstants
public import Papers.arxiv_2201_00127.JacobiWeights

/-!
# Jacobi-Relative Extremal Sequences for $L(n; p')$

Complete characterizations of $D$-extremal and $C$-extremal sequences for the prime-relative
Jacobi weight set $L(n; p') = \{a \in U(n) : (a / n) = (a / p')\}$ over $\mathbb{Z}/n\mathbb{Z}$
when $n$ is squarefree with every prime divisor at least $7$ and $\Omega(n) \ne 2$, including
the $\Omega(n) = 3$ classification and the $n = 1001 = 7 \cdot 11 \cdot 13$ witness, following
Mondal, Paul, and Paul (`arXiv:2201.00127`).

## Main declarations

* `isDExtremalSeq_jacobiEqPrimeSet_of_unitSet`, `isDExtremalSeq_jacobiEqPrimeSet_iff_unitSet`:
  coincidence of $D$-extremal sequences for $L(n; p')$ and $U(n)$ when $\Omega(n) \ne 2, 3$.
* `isDExtremalSeq_jacobiEqPrimeSet_iff_of_cardFactors_eq_three`,
  `isDExtremalSeq_jacobiEqPrimeSet_thousandOne_witness`: complete classification of $D$-extremal
  sequences for $L(n; p')$ when $\Omega(n) = 3$, together with a concrete witness on
  $n = 1001 = 7 \cdot 11 \cdot 13$.
* `isCExtremalSeq_jacobiEqPrimeSet_of_unitSet`, `isCExtremalSeq_jacobiEqPrimeSet_iff_unitSet`:
  coincidence of $C$-extremal sequences for $L(n; p')$ and $U(n)$ when $\Omega(n) \ne 2$.

## Source correspondence

Sections 1, 6, 7, and 8 of `main.tex` (`arXiv:2201.00127`):
*  (Remark 6.1),  (Theorem 6.2), and Section  (Bullet 4) —
  `isDExtremalSeq_jacobiEqPrimeSet_of_unitSet`, `isDExtremalSeq_jacobiEqPrimeSet_iff_unitSet`.
*  (Theorem 6.4) and Section 8 (, concluding remarks) —
  `isDExtremalSeq_jacobiEqPrimeSet_iff_of_cardFactors_eq_three`,
  `isDExtremalSeq_jacobiEqPrimeSet_thousandOne_witness`.
*  (Remark 7.1),  (Theorem 7.2), and Section  (Bullet 3) —
  `isCExtremalSeq_jacobiEqPrimeSet_of_unitSet`, `isCExtremalSeq_jacobiEqPrimeSet_iff_unitSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00127

open ZMod AddCommMonoid
open scoped List

/-! ### 1. Counting, permutation, and factorization helpers -/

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

private lemma perm_filter_append_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter (fun x ↦ !p x))
  | [] => List.Perm.nil
  | x :: L => by
    have ih := perm_filter_append_not p L
    cases h : p x with
    | false => simpa [List.filter, h] using (ih.cons x).trans List.perm_middle.symm
    | true => simpa [List.filter, h] using ih.cons x

private lemma perm_three_of_ne_aux {α : Type*} (a b c : α) (i₁ i₂ : Fin 3) (hne : i₁ ≠ i₂) :
    ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧
      [a, b, c].Perm [[a, b, c][i₁.1], [a, b, c][i₂.1], [a, b, c][i₃.1]] := by
  fin_cases i₁ <;> fin_cases i₂
  · exact absurd rfl hne
  · exact ⟨2, by decide, by decide, List.Perm.refl _⟩
  · exact ⟨1, by decide, by decide, List.Perm.cons a (List.Perm.swap b c []).symm⟩
  · exact ⟨2, by decide, by decide, (List.Perm.swap a b [c]).symm⟩
  · exact absurd rfl hne
  · exact ⟨0, by decide, by decide,
      (List.Perm.swap a b [c]).symm.trans (List.Perm.cons b (List.Perm.swap a c []).symm)⟩
  · exact ⟨1, by decide, by decide,
      (List.Perm.cons a (List.Perm.swap b c []).symm).trans (List.Perm.swap a c [b]).symm⟩
  · exact ⟨0, by decide, by decide,
      (List.Perm.swap a b [c]).symm.trans ((List.Perm.cons b (List.Perm.swap a c []).symm).trans
        (List.Perm.swap b c [a]).symm)⟩
  · exact absurd rfl hne

private lemma perm_three_of_ne {α : Type*} :
    ∀ (S : List α), S.length = 3 → ∀ (i₁ i₂ : Fin S.length), i₁ ≠ i₂ →
      ∃ i₃ : Fin S.length, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ S.Perm [S[i₁], S[i₂], S[i₃]]
  | [a, b, c], _, i₁, i₂, hne => by
    obtain ⟨i₃, h₁, h₂, hp⟩ := perm_three_of_ne_aux a b c ⟨i₁.1, i₁.2⟩ ⟨i₂.1, i₂.2⟩
      (fun h ↦ hne (Fin.ext (congrArg Fin.val h)))
    exact ⟨⟨i₃.1, i₃.2⟩, fun h ↦ h₁ (Fin.ext (congrArg Fin.val h)),
      fun h ↦ h₂ (Fin.ext (congrArg Fin.val h)), hp⟩

private lemma coprime_div_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hdvd : d ∣ n) :
    d.Coprime (n / d) :=
  (Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hdvd).symm ▸ hsq)).symm

private lemma cardFactors_eq_one_of_dvd {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime)
    (hdvd : p ∣ n) (h1 : ArithmeticFunction.cardFactors n = 1) : n = p := by
  have hnp : n.Prime := (squarefree_cardFactors_eq_one_iff_prime hsq).mp h1
  exact ((Nat.prime_dvd_prime_iff_eq hp hnp).mp hdvd).symm

private lemma filter_castHom_ne_zero_eq_filter_coprime {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hdvd : p ∣ n) (S : List (ZMod n)) :
    (Finset.univ.filter fun i : Fin S.length ↦ ZMod.castHom hdvd (ZMod p) S[i] ≠ 0) =
      Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    val_coprime_prime_iff_castHom_ne_zero hp hdvd]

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

private lemma unitSet_subset_image_jacobiEqPrimeSet_of_cardFactors_eq_three {n p' p : ℕ}
    (hn : Odd n) (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n) (hp : p.Prime)
    (hdvd : p ∣ n) (hpp' : p ≠ p') (hΩ3 : ArithmeticFunction.cardFactors n = 3)
    {hm : n / p ∣ n} :
    unitSet (n / p) ⊆ ZMod.castHom hm (ZMod (n / p)) '' jacobiEqPrimeSet n p' := by
  have hm_sq : Squarefree (n / p) := hsq.squarefree_of_dvd hm
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁₂, hm_eq⟩ :=
    (squarefree_cardFactors_eq_two_iff_exists_mul_primes hm_sq).mp (by omega)
  have hp'p_cop : p'.Coprime p :=
    hp'.coprime_iff_not_dvd.mpr fun h ↦ hpp' ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h).symm
  have hp'_div_m : p' ∣ n / p :=
    hp'p_cop.dvd_of_dvd_mul_right ((Nat.div_mul_cancel hdvd).symm ▸ hdvd')
  have hcop_pm : p.Coprime (n / p) := coprime_div_of_squarefree hsq hdvd
  rw [hm_eq] at hp'_div_m
  rcases hp'.dvd_mul.mp hp'_div_m with hpr₁ | hpr₂
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hr₁).mp hpr₁
    have hpr₂_ne : p ≠ r₂ := fun h ↦ hp.coprime_iff_not_dvd.mp hcop_pm
      (hm_eq ▸ dvd_mul_of_dvd_right (h ▸ dvd_rfl) p')
    have hn_eq : n = p' * p * r₂ := by
      calc n = (n / p) * p := (Nat.div_mul_cancel hdvd).symm
        _ = p' * p * r₂ := by rw [hm_eq]; ring
    exact unitSet_subset_image_jacobiEqPrimeSet_of_mul_three_primes hn hn_eq hp' hp hr₂
      hpp'.symm hr₁₂ hpr₂_ne
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hr₂).mp hpr₂
    have hpr₁_ne : p ≠ r₁ := fun h ↦ hp.coprime_iff_not_dvd.mp hcop_pm
      (hm_eq ▸ dvd_mul_of_dvd_left (h ▸ dvd_rfl) p')
    have hn_eq : n = p' * p * r₁ := by
      calc n = (n / p) * p := (Nat.div_mul_cancel hdvd).symm
        _ = p' * p * r₁ := by rw [hm_eq]; ring
    exact unitSet_subset_image_jacobiEqPrimeSet_of_mul_three_primes hn hn_eq hp' hp hr₁
      hpp'.symm hr₁₂.symm hpr₁_ne

/-! ### 2. $D$-extremal sequences for $L(n; p')$ ($\Omega(n) \ne 2, 3$ and $\Omega(n) = 3$) -/

/-- When $n$ is squarefree with prime divisors at least $7$, $p' \mid n$ is prime, and
$\Omega(n) \ne 2$, every $D$-extremal sequence for $U(n)$ is $D$-extremal for $L(n; p')$. -/
theorem isDExtremalSeq_jacobiEqPrimeSet_of_unitSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) {S : List (ZMod n)}
    (hU : AddCommMonoid.IsDExtremalSeq (unitSet n) S) :
    AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet n p') S :=
  hU.of_subset_of_weightedDavenportConst_eq (jacobiEqPrimeSet_subset_unitSet n p')
    ((weightedDavenportConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7).trans
      (weightedDavenportConst_unitSet (squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7)).symm)

/-- For squarefree $n$ with every prime divisor at least $7$, $p' \mid n$ prime, and
$\Omega(n) \ne 2, 3$, a sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$ is $D$-extremal for $L(n; p')$
if and only if $S$ is $D$-extremal for $U(n)$. -/
theorem isDExtremalSeq_jacobiEqPrimeSet_iff_unitSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (hne3 : ArithmeticFunction.cardFactors n ≠ 3) (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q)
    {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet n p') S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hΩ_pos : 0 < ArithmeticFunction.cardFactors n := by
    rw [hsq.cardFactors_eq_card_primeFactors]
    exact Finset.card_pos.mpr ⟨p', Nat.mem_primeFactors.mpr ⟨hp', hdvd', hn.pos.ne'⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hΩ_pos.ne') with hΩ1 | hΩ1
  · obtain rfl := cardFactors_eq_one_of_dvd hsq hp' hdvd' hΩ1.symm
    rw [jacobiEqPrimeSet_self n]
  · have hΩ4 : 4 ≤ ArithmeticFunction.cardFactors n := by omega
    refine ⟨fun hS ↦ ?_, isDExtremalSeq_jacobiEqPrimeSet_of_unitSet hsq hp' hdvd' hne2 h7⟩
    obtain ⟨hlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hS
    rw [weightedDavenportConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7] at hlen
    have hS0 : (0 : ZMod n) ∉ S := fun h0 ↦
      hnot (AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem (jacobiEqPrimeSet_nonempty hdvd') h0)
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · exact False.elim (hnot ((isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime hsq hp'
        hdvd' h7 hS0 hcop).1 (by omega)))
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let T : List (ZMod n) := S.filter (fun x ↦ !b x)
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have hm_sq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hm_7 : ∀ q : ℕ, q.Prime → q ∣ n / p → 7 ≤ q := fun q hq hqm ↦
        h7 q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hdvd))
      have hm_np : ¬ (n / p).Prime := fun hmp ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hdiv; omega
      have hTdvd : ∀ x ∈ T, (p : ZMod n) ∣ x := dvd_of_mem_filter_not_castHom hdvd S
      have hsum := length_eq_length_filter_add b S
      change S.length = (S.filter b).length + T.length at hsum
      change (S.filter b).length ≤ 1 at hflen
      by_cases hfb0 : (S.filter b).length = 0
      · exact False.elim (hnot ((hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime hn hsq hp'
          hdvd' hp hdvd hTdvd (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
            (jacobiOneSet_nonempty (n / p)) (by
              rw [weightedDavenportConst_jacobiOneSet hm_np hm_sq hm_7, List.length_map]
              omega))).sublist List.filter_sublist))
      · obtain ⟨y, hy_eq⟩ := List.length_eq_one_iff.mp (by omega : (S.filter b).length = 1)
        have hy_mem : y ∈ S.filter b := hy_eq ▸ List.mem_singleton_self y
        have hy : ¬ ((p : ZMod n) ∣ y) :=
          mt (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd y).mp
            (of_decide_eq_true (List.mem_filter.mp hy_mem).2)
        have hperm : S.Perm (y :: T) := by simpa [hy_eq, T] using perm_filter_append_not b S
        have hT_ext_S : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p))
            (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
          rw [AddCommMonoid.isDExtremalSeq_iff,
            weightedDavenportConst_jacobiOneSet hm_np hm_sq hm_7, List.length_map]
          refine ⟨by omega, fun hsub ↦ ?_⟩
          exact hnot ((hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime hn hsq hp' hdvd'
            hp hdvd hTdvd hsub).sublist List.filter_sublist)
        have hT_ext_U : AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
            (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) :=
          isDExtremalSeq_unitSet_of_jacobiOneSet hm_sq hm_7 hT_ext_S (by omega)
        exact ZMod.isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd
          (coprime_div_of_squarefree hsq hdvd) hperm hy hTdvd hT_ext_U

private lemma not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_extl3_left {n p' : ℕ}
    (hn : Odd n) (hsq : Squarefree n) (hp' : p'.Prime) (hdvd' : p' ∣ n)
    {x₁ x₂ x₃ : ZMod n}
    (hext12 : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p'))
      ([x₁, x₂].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')))))
    (hx₃_dvd : ((n / p' : ℕ) : ZMod n) ∣ x₃) (hx₃_ne : x₃ ≠ 0) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') [x₁, x₂, x₃] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : Fact p'.Prime := ⟨hp'⟩
  let m := n / p'
  have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd'
  have hm_odd : Odd m := hn.of_dvd_nat hm
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  have hcop : m.Coprime p' := (coprime_div_of_squarefree hsq hdvd').symm
  let πm := ZMod.castHom hm (ZMod m)
  let πp' := ZMod.castHom hdvd' (ZMod p')
  have hx₃_m : πm x₃ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero hm x₃).mp hx₃_dvd
  have hx₃_p' : πp' x₃ ≠ 0 := fun h0 ↦ hx₃_ne (by
    let e := (ZMod.ringEquivCongr (Nat.div_mul_cancel hdvd').symm).trans
      (ZMod.chineseRemainder hcop)
    apply e.injective; rw [map_zero]
    exact Prod.ext
      (by
        have h1 := RingHom.congr_fun (RingHom.ext_zmod
          ((RingHom.fst _ _).comp e.toRingHom) πm) x₃
        simpa using h1.trans hx₃_m)
      (by
        have h2 := RingHom.congr_fun (RingHom.ext_zmod
          ((RingHom.snd _ _).comp e.toRingHom) πp') x₃
        simpa using h2.trans h0))
  obtain ⟨-, hnot12⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hext12
  intro hsub
  obtain ⟨W, hWsub, hWwzs⟩ := AddCommMonoid.hasWeightedZeroSumSubseq_iff.mp hsub
  have hW_cases : W <+ [x₁, x₂] ∨ ∃ U : List (ZMod n), U <+ [x₁, x₂] ∧ W = U ++ [x₃] := by
    have hWsub' : W <+ [x₁, x₂] ++ [x₃] := hWsub
    rcases List.sublist_append_iff.mp hWsub' with ⟨W₁, W₂, rfl, h1, h2⟩
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · exact Or.inl (by simpa using h1)
    · exact Or.inr ⟨W₁, h1, rfl⟩
  rcases hW_cases with hW12 | ⟨U, hU12, rfl⟩
  · have hW' := (hWwzs.map_ringHom πm).mono
      (image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet hn hp' hdvd')
    exact hnot12 (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨W.map πm, hW12.map πm, hW'⟩)
  · rcases eq_or_ne U [] with rfl | hUne
    · obtain ⟨w, hwL, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hWwzs
      have hw_u : πp' w ∈ unitSet p' := (ZMod.image_castHom_unitSet hdvd').subset
        ⟨w, jacobiEqPrimeSet_subset_unitSet n p' hwL, rfl⟩
      have h0 : πp' (w • x₃) = 0 := by rw [hsum, map_zero]
      rw [smul_eq_mul, map_mul] at h0
      rcases mul_eq_zero.mp h0 with hwp | hxp
      · exact hp'.ne_one (zero_mem_unitSet_iff.mp (hwp ▸ hw_u))
      · exact hx₃_p' hxp
    · obtain ⟨hUne', w, hwL, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp hWwzs
      have hlen : (U ++ [x₃]).length = U.length + 1 := by simp
      have hmap0 : πm (∑ i : Fin (U ++ [x₃]).length, w i • (U ++ [x₃])[i]) = 0 := by
        rw [hsum, map_zero]
      simp only [map_sum, smul_eq_mul, map_mul] at hmap0
      rw [← (finCongr hlen).symm.sum_comp] at hmap0
      have hsplit : ∑ i : Fin (U.length + 1),
          πm (w ((finCongr hlen).symm i)) * πm (U ++ [x₃])[(finCongr hlen).symm i] =
          ∑ j : Fin U.length, πm (w ((finCongr hlen).symm j.castSucc)) * πm U[j] := by
        rw [Fin.sum_univ_castSucc]
        simp [List.getElem_append_left, hx₃_m]
      rw [hsplit] at hmap0
      have hUwzs' : AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet m) (U.map πm) := by
        rw [AddCommMonoid.isWeightedZeroSumSeq_iff_fin]
        refine ⟨by simpa using hUne,
          fun i ↦ πm (w ((finCongr hlen).symm (i.cast (List.length_map πm)).castSucc)),
          fun i ↦ image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet hn hp' hdvd'
            ⟨_, hwL _, rfl⟩, ?_⟩
        rw [← (finCongr (List.length_map πm)).symm.sum_comp]
        simpa [smul_eq_mul] using hmap0
      exact hnot12 (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr
        ⟨U.map πm, hU12.map πm, hUwzs'⟩)

private lemma not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_extl3_right {n p' : ℕ}
    (hn : Odd n) (hp' : p'.Prime) (hdvd' : p' ∣ n) {x₁ x₂ x₃ : ZMod n}
    (hx₁ : ¬ ((p' : ZMod n) ∣ x₁)) (hx₂ : (p' : ZMod n) ∣ x₂) (hx₃ : (p' : ZMod n) ∣ x₃)
    (hext23 : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p'))
      ([x₂, x₃].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p'))))) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') [x₁, x₂, x₃] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : Fact p'.Prime := ⟨hp'⟩
  let m := n / p'
  let πm := ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod m)
  let πp' := ZMod.castHom hdvd' (ZMod p')
  have hx₁_p' : πp' x₁ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd' x₁).mpr hx₁
  have hx₂_p' : πp' x₂ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd' x₂).mp hx₂
  have hx₃_p' : πp' x₃ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd' x₃).mp hx₃
  obtain ⟨-, hnot23⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hext23
  intro hsub
  obtain ⟨W, hWsub, hWwzs⟩ := AddCommMonoid.hasWeightedZeroSumSubseq_iff.mp hsub
  rcases List.sublist_cons_iff.mp hWsub with hW23 | ⟨W', rfl, hW'23⟩
  · exact hnot23 (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨W.map πm, hW23.map πm,
      (hWwzs.map_ringHom πm).mono
        (image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet hn hp' hdvd')⟩)
  · obtain ⟨-, w, hwL, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp hWwzs
    have hmap0 : πp' (∑ i : Fin (W'.length + 1), w i • (x₁ :: W')[i.1]) = 0 := by
      simpa [Fin.getElem_fin] using congrArg πp' hsum
    rw [map_sum, Fin.sum_univ_succ] at hmap0
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      smul_eq_mul, map_mul] at hmap0
    have hrest : ∑ i : Fin W'.length, πp' (w i.succ) * πp' W'[i.1] = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : W'[i.1] ∈ [x₂, x₃] := hW'23.subset (List.getElem_mem i.2)
      rcases List.mem_cons.mp hmem with h2 | h3
      · simp [h2, hx₂_p']
      · simp [List.mem_singleton.mp h3, hx₃_p']
    rw [hrest, add_zero] at hmap0
    have hw0_u : πp' (w 0) ∈ unitSet p' :=
      (ZMod.image_castHom_unitSet hdvd').subset
        ⟨w 0, jacobiEqPrimeSet_subset_unitSet n p' (hwL _), rfl⟩
    rcases mul_eq_zero.mp hmap0 with hwp | hxp
    · exact hp'.ne_one (zero_mem_unitSet_iff.mp (hwp ▸ hw0_u))
    · exact hx₁_p' hxp

/-- Complete characterization of $D$-extremal sequences for $L(n; p')$ when $n$ is squarefree,
every prime divisor of $n$ is at least $7$, $p' \mid n$ is prime, and $\Omega(n) = 3$. -/
theorem isDExtremalSeq_jacobiEqPrimeSet_iff_of_cardFactors_eq_three {n p' : ℕ} (hsq : Squarefree n)
    (hp' : p'.Prime) (hdvd' : p' ∣ n) (hΩ3 : ArithmeticFunction.cardFactors n = 3)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet n p') S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet n) S ∨
        ∃ x₁ x₂ x₃ : ZMod n, S.Perm [x₁, x₂, x₃] ∧
          ((AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p'))
              ([x₁, x₂].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')))) ∧
              ((n / p' : ℕ) : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∨
            (¬ ((p' : ZMod n) ∣ x₁) ∧ (p' : ZMod n) ∣ x₂ ∧ (p' : ZMod n) ∣ x₃ ∧
              AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p'))
                ([x₂, x₃].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')))) ∧
              ¬ AddCommMonoid.IsDExtremalSeq (unitSet (n / p'))
                ([x₂, x₃].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')))))) := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hne2 : ArithmeticFunction.cardFactors n ≠ 2 := by omega
  let m := n / p'
  have hm : m ∣ n := Nat.div_dvd_of_dvd hdvd'
  have hm_odd : Odd m := hn.of_dvd_nat hm
  have hm_sq : Squarefree m := hsq.squarefree_of_dvd hm
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  have hm_div := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp' hdvd'
  have hm_np : ¬ m.Prime := fun hmp ↦ by
    rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hm_div; omega
  have hm_7 : ∀ q : ℕ, q.Prime → q ∣ m → 7 ≤ q := fun q hq hqm ↦
    h7 q hq (dvd_trans hqm hm)
  let πm := ZMod.castHom hm (ZMod m)
  let πp' := ZMod.castHom hdvd' (ZMod p')
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨hlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hS
    rw [weightedDavenportConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7, hΩ3] at hlen
    have hS0 : (0 : ZMod n) ∉ S := fun h0 ↦
      hnot (AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem (jacobiEqPrimeSet_nonempty hdvd') h0)
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · by_cases h3 : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
          3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
      · obtain ⟨p, hp, hpm, hp3⟩ := h3
        have hwzs := isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime hn hsq
          hp' hdvd' hcop (Or.inr ⟨p, hp, hpm, h7 p hp (dvd_trans hpm hm), hp3⟩)
        exact False.elim (hnot hwzs.hasWeightedZeroSumSubseq)
      · push Not at h3
        by_cases hunit : (Finset.univ.filter fun i : Fin (S.map πm).length ↦
            (S.map πm)[i] ∈ unitSet m).card ≤ 1
        · have hwzs := isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime hn hsq
            hp' hdvd' hcop (Or.inl hunit)
          exact False.elim (hnot hwzs.hasWeightedZeroSumSubseq)
        · rw [card_filter_fin_map πm S (fun y ↦ y ∈ unitSet m)] at hunit
          change ¬ (Finset.univ.filter fun j : Fin S.length ↦
            ZMod.castHom (Nat.div_dvd_of_dvd hdvd') (ZMod (n / p')) S[j] ∈
              unitSet (n / p')).card ≤ 1 at hunit
          have hcop' : ∀ q : ℕ, q.Prime → q ∣ m →
              (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime q).card ≤ 2 :=
            fun q hq hqm ↦ by have := h3 q hq hqm; omega
          obtain ⟨i₁, i₂, h₁₂, hi₁, hi₂, hother⟩ :=
            exists_two_units_map_other_zero hn hsq hdvd' hcop' (by omega)
          obtain ⟨i₃, hi₃₁, hi₃₂, hperm⟩ := perm_three_of_ne S (by omega) i₁ i₂ h₁₂
          let x₁ := S[i₁]; let x₂ := S[i₂]; let x₃ := S[i₃]
          have hx₃_m : πm x₃ = 0 := hother i₃ hi₃₁ hi₃₂
          have hx₃_dvd : ((n / p' : ℕ) : ZMod n) ∣ x₃ :=
            (ZMod.natCast_dvd_iff_castHom_eq_zero hm x₃).mpr hx₃_m
          have hx₃_ne : x₃ ≠ 0 := fun h0 ↦ hS0 (h0 ▸ List.getElem_mem i₃.2)
          have hnot12 : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiOneSet m)
              ([x₁, x₂].map πm) := by
            intro hsub12
            obtain ⟨W', hW'sub, hW'wzs⟩ := AddCommMonoid.hasWeightedZeroSumSubseq_iff.mp hsub12
            have h12_wzs : AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet m)
                ([x₁, x₂].map πm) := by
              have hm_ne1 : m ≠ 1 := fun h1 ↦ by
                change n / p' = 1 at h1
                have := hm_div
                rw [h1, ArithmeticFunction.cardFactors_one, zero_add] at this
                omega
              rw [List.map_cons, List.map_singleton] at hW'sub ⊢
              rcases List.sublist_cons_iff.mp hW'sub with hsub2 | ⟨U, rfl, hUsub⟩
              · rcases List.sublist_singleton.mp hsub2 with rfl | rfl
                · exact absurd rfl hW'wzs.ne_nil
                · obtain ⟨w, hwS, hsum⟩ :=
                    AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hW'wzs
                  have hprod_u := mul_mem_unitSet (jacobiOneSet_subset_unitSet m hwS) hi₂
                  exact absurd (zero_mem_unitSet_iff.mp
                    ((by simpa [smul_eq_mul] using hsum : w * πm x₂ = 0) ▸ hprod_u)) hm_ne1
              · rcases List.sublist_singleton.mp hUsub with rfl | rfl
                · obtain ⟨w, hwS, hsum⟩ :=
                    AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hW'wzs
                  have hprod_u := mul_mem_unitSet (jacobiOneSet_subset_unitSet m hwS) hi₁
                  exact absurd (zero_mem_unitSet_iff.mp
                    ((by simpa [smul_eq_mul] using hsum : w * πm x₁ = 0) ▸ hprod_u)) hm_ne1
                · exact hW'wzs
            have hm_wzs : AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet m)
                ([x₁, x₂, x₃].map πm) := by
              have hmap3 : [x₁, x₂, x₃].map πm = [x₁, x₂].map πm ++ [0] := by simp [hx₃_m]
              rw [hmap3]
              exact h12_wzs.append_singleton_zero (jacobiOneSet_nonempty m)
            have hp'_wzs : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p')
                ([x₁, x₂, x₃].map πp') := by
              have hp'_odd : Odd p' := hn.of_dvd_nat hdvd'
              rw [isWeightedZeroSumSeq_unitSet_prime_iff_card_filter hp' hp'_odd (by simp),
                card_filter_fin_map πp' [x₁, x₂, x₃] (fun y ↦ y ≠ 0),
                filter_castHom_ne_zero_eq_filter_coprime hp' hdvd' [x₁, x₂, x₃]]
              have hcard_eq : (Finset.univ.filter fun i : Fin [x₁, x₂, x₃].length ↦
                  [x₁, x₂, x₃][i].val.Coprime p').card =
                  (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p').card := by
                rw [card_filter_fin_getElem_eq_length_filter (fun z : ZMod n ↦ z.val.Coprime p'),
                  card_filter_fin_getElem_eq_length_filter (fun z : ZMod n ↦ z.val.Coprime p')]
                exact (hperm.filter _).length_eq.symm
              have h2 := hcop p' hp' hdvd'
              omega
            have h3_wzs : AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p')
                [x₁, x₂, x₃] :=
              (isWeightedZeroSumSeq_jacobiEqPrimeSet_iff hn hsq hp' hdvd').mpr ⟨hm_wzs, hp'_wzs⟩
            exact hnot ((hperm.symm.isWeightedZeroSumSeq_iff.mp h3_wzs).hasWeightedZeroSumSubseq)
          refine Or.inr ⟨x₁, x₂, x₃, hperm, Or.inl ⟨?_, hx₃_dvd, hx₃_ne⟩⟩
          change ArithmeticFunction.cardFactors m + 1 = ArithmeticFunction.cardFactors n at hm_div
          rw [AddCommMonoid.isDExtremalSeq_iff,
            weightedDavenportConst_jacobiOneSet hm_np hm_sq hm_7]
          exact ⟨by simp; omega, hnot12⟩
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let T : List (ZMod n) := S.filter (fun x ↦ !b x)
      have hp_sq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨(hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)).pos.ne'⟩
      have hdiv_p := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hp_np : ¬ (n / p).Prime := fun hmp ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hdiv_p; omega
      have hp_7 : ∀ q : ℕ, q.Prime → q ∣ n / p → 7 ≤ q := fun q hq hqm ↦
        h7 q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hdvd))
      have hTdvd : ∀ x ∈ T, (p : ZMod n) ∣ x := dvd_of_mem_filter_not_castHom hdvd S
      have hsum := length_eq_length_filter_add b S
      change S.length = (S.filter b).length + T.length at hsum
      change (S.filter b).length ≤ 1 at hflen
      by_cases hfb0 : (S.filter b).length = 0
      · exact False.elim (hnot ((hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime hn hsq hp'
          hdvd' hp hdvd hTdvd (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
            (jacobiOneSet_nonempty (n / p)) (by
              rw [weightedDavenportConst_jacobiOneSet hp_np hp_sq hp_7, List.length_map]
              omega))).sublist List.filter_sublist))
      · obtain ⟨x₁, hx₁_eq⟩ := List.length_eq_one_iff.mp (by omega : (S.filter b).length = 1)
        have hx₁_mem : x₁ ∈ S.filter b := hx₁_eq ▸ List.mem_singleton_self x₁
        have hx₁_ndvd : ¬ ((p : ZMod n) ∣ x₁) :=
          mt (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x₁).mp
            (of_decide_eq_true (List.mem_filter.mp hx₁_mem).2)
        have hT_ext_S : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p))
            (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
          rw [AddCommMonoid.isDExtremalSeq_iff,
            weightedDavenportConst_jacobiOneSet hp_np hp_sq hp_7, List.length_map]
          refine ⟨by omega, fun hsub ↦ ?_⟩
          exact hnot ((hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dvd_prime hn hsq hp' hdvd'
            hp hdvd hTdvd hsub).sublist List.filter_sublist)
        by_cases hpp' : p = p'
        · subst hpp'
          obtain ⟨x₂, x₃, hx23_eq⟩ := List.length_eq_two.mp (by omega : T.length = 2)
          have hperm : S.Perm [x₁, x₂, x₃] := by
            simpa [hx₁_eq, hx23_eq, T] using perm_filter_append_not b S
          have hx₂_dvd : (p : ZMod n) ∣ x₂ := hTdvd x₂ (hx23_eq ▸ List.mem_cons_self)
          have hx₃_dvd : (p : ZMod n) ∣ x₃ :=
            hTdvd x₃ (hx23_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hext23 : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (n / p))
              ([x₂, x₃].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
            simpa [hx23_eq] using hT_ext_S
          by_cases hU23 : AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
              ([x₂, x₃].map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))
          · refine Or.inl (ZMod.isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd
              (coprime_div_of_squarefree hsq hdvd) hperm hx₁_ndvd (hx23_eq ▸ hTdvd) ?_)
            simpa [hx23_eq] using hU23
          · exact Or.inr ⟨x₁, x₂, x₃, hperm, Or.inr ⟨hx₁_ndvd, hx₂_dvd, hx₃_dvd, hext23, hU23⟩⟩
        · have hnot_U : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / p))
              (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := fun hsub ↦
            hnot ((ZMod.hasWeightedZeroSumSubseq_of_dvd_div_of_coprime hdvd
              (coprime_div_of_squarefree hsq hdvd) hTdvd
              (unitSet_subset_image_jacobiEqPrimeSet_of_cardFactors_eq_three hn hsq hp' hdvd' hp
                hdvd hpp' hΩ3) hsub).sublist List.filter_sublist)
          have hT_ext_U : AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
              (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
            rw [AddCommMonoid.isDExtremalSeq_iff,
              weightedDavenportConst_unitSet (hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)),
              List.length_map]
            exact ⟨by omega, hnot_U⟩
          have hperm : S.Perm (x₁ :: T) := by simpa [hx₁_eq, T] using perm_filter_append_not b S
          exact Or.inl (ZMod.isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd
            (coprime_div_of_squarefree hsq hdvd) hperm hx₁_ndvd hTdvd hT_ext_U)
  · rintro (hU | ⟨x₁, x₂, x₃, hperm, ⟨hext12, hx₃_dvd, hx₃_ne⟩ | ⟨hx₁, hx₂, hx₃, hext23, -⟩⟩)
    · exact isDExtremalSeq_jacobiEqPrimeSet_of_unitSet hsq hp' hdvd' hne2 h7 hU
    all_goals
      rw [hperm.isDExtremalSeq_iff, AddCommMonoid.isDExtremalSeq_iff,
        weightedDavenportConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7, hΩ3]
    · exact ⟨rfl, not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_extl3_left hn hsq hp' hdvd'
        hext12 hx₃_dvd hx₃_ne⟩
    · exact ⟨rfl, not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_extl3_right hn hp' hdvd'
        hx₁ hx₂ hx₃ hext23⟩

/-- Concrete non-vacuity and Section 8 witness for $\Omega(n) = 3$: on $n = 1001 = 7 \cdot 11
\cdot 13$ with $p' = 7$, the sequence $S = [1, 714, 714]$ is $D$-extremal for $L(1001; 7)$
(via the second branch of the $\Omega(n) = 3$ classification, since $714 \equiv -1 \pmod{143}$
gives the $S(143)$-extremal pair $[-1, -1]$) yet is not $D$-extremal for $U(1001)$. -/
theorem isDExtremalSeq_jacobiEqPrimeSet_thousandOne_witness :
    Squarefree 1001 ∧
      Nat.Prime 7 ∧
      7 ∣ 1001 ∧
      ArithmeticFunction.cardFactors 1001 = 3 ∧
      AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 1001 7) ([1, 714, 714] : List (ZMod 1001)) ∧
      ¬ AddCommMonoid.IsDExtremalSeq (unitSet 1001) ([1, 714, 714] : List (ZMod 1001)) := by
  have h1001 : 1001 = 7 * (11 * 13) := rfl
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hsq143 : Squarefree (11 * 13) :=
    (Nat.squarefree_mul (hp11.coprime_iff_not_dvd.mpr (by decide))).mpr
      ⟨hp11.squarefree, hp13.squarefree⟩
  have hsq1001 : Squarefree 1001 := by
    rw [h1001]
    exact (Nat.squarefree_mul (hp7.coprime_iff_not_dvd.mpr (by decide))).mpr
      ⟨hp7.squarefree, hsq143⟩
  have hΩ143 : ArithmeticFunction.cardFactors (11 * 13) = 2 := by
    rw [ArithmeticFunction.cardFactors_mul hp11.ne_zero hp13.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp11,
      ArithmeticFunction.cardFactors_apply_prime hp13]
  have hΩ1001 : ArithmeticFunction.cardFactors 1001 = 3 := by
    rw [h1001, ArithmeticFunction.cardFactors_mul hp7.ne_zero (by decide),
      ArithmeticFunction.cardFactors_apply_prime hp7, hΩ143]
  have hdvd7 : 7 ∣ 1001 := ⟨143, rfl⟩
  have h7_all : ∀ q : ℕ, q.Prime → q ∣ 1001 → 7 ≤ q := fun q hq hqdvd ↦ by
    rw [h1001] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with h7 | h143
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp7).mp h7]
    · rcases hq.dvd_mul.mp h143 with h11 | h13
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp11).mp h11]; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp13).mp h13]; decide
  have h7_143 : ∀ q : ℕ, q.Prime → q ∣ 11 * 13 → 7 ≤ q := fun q hq hqdvd ↦
    h7_all q hq (dvd_trans hqdvd ⟨7, by norm_num⟩)
  have h714_m : ZMod.castHom (Nat.div_dvd_of_dvd hdvd7) (ZMod (1001 / 7))
      (714 : ZMod 1001) = (-1 : ZMod (1001 / 7)) := by
    have h : ZMod.castHom (by decide : 143 ∣ 1001) (ZMod 143) (714 : ZMod 1001) = -1 := by decide
    exact h
  have hm1_u : (-1 : ZMod 143) ∈ unitSet 143 := by decide
  have hm1_not_S : (-1 : ZMod 143) ∉ jacobiOneSet 143 := fun h ↦ by
    have := (neg_one_mem_jacobiOneSet_iff ⟨71, rfl⟩).mp h; omega
  have hext23 : AddCommMonoid.IsDExtremalSeq (jacobiOneSet (1001 / 7))
      ([(714 : ZMod 1001), 714].map
        (ZMod.castHom (Nat.div_dvd_of_dvd hdvd7) (ZMod (1001 / 7)))) := by
    rw [List.map_cons, List.map_singleton, h714_m]
    change AddCommMonoid.IsDExtremalSeq (jacobiOneSet 143) ([-1, -1] : List (ZMod 143))
    refine (isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two hsq143
      (by decide : ¬ Nat.Prime 143) h7_143 hΩ143).mpr (Or.inr ?_)
    exact ⟨-1, -1, rfl, Or.inr ⟨⟨hm1_u, hm1_not_S⟩, by simp⟩⟩
  have hnot_U23 : ¬ AddCommMonoid.IsDExtremalSeq (unitSet (1001 / 7))
      ([(714 : ZMod 1001), 714].map
        (ZMod.castHom (Nat.div_dvd_of_dvd hdvd7) (ZMod (1001 / 7)))) := by
    rw [List.map_cons, List.map_singleton, h714_m]
    change ¬ AddCommMonoid.IsDExtremalSeq (unitSet 143) ([-1, -1] : List (ZMod 143))
    intro hU
    have h2u : 2 ≤ (Finset.univ.filter fun i : Fin ([-1, -1] : List (ZMod 143)).length ↦
        ([-1, -1] : List (ZMod 143))[i] ∈ unitSet 143).card := by
      rw [Finset.filter_true_of_mem fun i _ ↦ by fin_cases i <;> exact hm1_u]
      simp
    exact (AddCommMonoid.isDExtremalSeq_iff.mp hU).2
      (isWeightedZeroSumSeq_unitSet_of_two_units ⟨71, rfl⟩ h2u).hasWeightedZeroSumSubseq
  have hD_L : AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 1001 7)
      ([1, 714, 714] : List (ZMod 1001)) := by
    rw [isDExtremalSeq_jacobiEqPrimeSet_iff_of_cardFactors_eq_three hsq1001 hp7 hdvd7 hΩ1001
      h7_all]
    refine Or.inr ⟨1, 714, 714, List.Perm.refl _, Or.inr ⟨?_, ?_, ?_, hext23, hnot_U23⟩⟩
    · intro h7dvd1
      have h0 := (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd7 (1 : ZMod 1001)).mp h7dvd1
      rw [map_one] at h0; exact absurd h0 (by decide)
    · exact ⟨102, by decide⟩
    · exact ⟨102, by decide⟩
  have hnot_D_U : ¬ AddCommMonoid.IsDExtremalSeq (unitSet 1001)
      ([1, 714, 714] : List (ZMod 1001)) := by
    intro hU
    have hsub : ([714, 714] : List (ZMod 1001)) <+ [1, 714, 714] :=
      List.sublist_cons_self 1 [714, 714]
    have hwzs : AddCommMonoid.IsWeightedZeroSumSeq (unitSet 1001)
        ([714, 714] : List (ZMod 1001)) :=
      AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mpr
        ⟨1, one_mem_unitSet 1001, -1, neg_mem_unitSet_iff.mpr (one_mem_unitSet 1001), by decide⟩
    exact (AddCommMonoid.isDExtremalSeq_iff.mp hU).2
      (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨[714, 714], hsub, hwzs⟩)
  exact ⟨hsq1001, hp7, hdvd7, hΩ1001, hD_L, hnot_D_U⟩

/-! ### 3. $C$-extremal sequences for $L(n; p')$ ($\Omega(n) \ne 2$) -/

/-- When $n$ is squarefree with prime divisors at least $7$, $p' \mid n$ is prime, and
$\Omega(n) \ne 2$, every $C$-extremal sequence for $U(n)$ is $C$-extremal for $L(n; p')$. -/
theorem isCExtremalSeq_jacobiEqPrimeSet_of_unitSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) {S : List (ZMod n)}
    (hU : AddCommMonoid.IsCExtremalSeq (unitSet n) S) :
    AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet n p') S :=
  hU.of_subset_of_weightedConsecZeroSumConst_eq (jacobiEqPrimeSet_subset_unitSet n p')
    ((weightedConsecZeroSumConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7).trans
      (weightedConsecZeroSumConst_unitSet
        (squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7)).symm)

/-- For squarefree $n$ with every prime divisor at least $7$, $p' \mid n$ prime, and
$\Omega(n) \ne 2$, a sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$ is $C$-extremal for $L(n; p')$
if and only if $S$ is $C$-extremal for $U(n)$. -/
theorem isCExtremalSeq_jacobiEqPrimeSet_iff_unitSet {n p' : ℕ} (hsq : Squarefree n) (hp' : p'.Prime)
    (hdvd' : p' ∣ n) (hne2 : ArithmeticFunction.cardFactors n ≠ 2)
    (h7 : ∀ q : ℕ, q.Prime → q ∣ n → 7 ≤ q) {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet n p') S ↔
      AddCommMonoid.IsCExtremalSeq (unitSet n) S := by
  have hn : Odd n := squarefree_odd_of_forall_prime_dvd_ge_seven hsq h7
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hΩ_pos : 0 < ArithmeticFunction.cardFactors n := by
    rw [hsq.cardFactors_eq_card_primeFactors]
    exact Finset.card_pos.mpr ⟨p', Nat.mem_primeFactors.mpr ⟨hp', hdvd', hn.pos.ne'⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hΩ_pos.ne') with hΩ1 | hΩ1
  · obtain rfl := cardFactors_eq_one_of_dvd hsq hp' hdvd' hΩ1.symm
    rw [jacobiEqPrimeSet_self n]
  · have hΩ3 : 3 ≤ ArithmeticFunction.cardFactors n := by omega
    refine ⟨fun hS ↦ ?_, isCExtremalSeq_jacobiEqPrimeSet_of_unitSet hsq hp' hdvd' hne2 h7⟩
    obtain ⟨hlen, hnot⟩ := AddCommMonoid.isCExtremalSeq_iff.mp hS
    rw [weightedConsecZeroSumConst_jacobiEqPrimeSet hsq hp' hdvd' hne2 h7] at hlen
    have hS0 : (0 : ZMod n) ∉ S := fun h0 ↦
      hnot (AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem (jacobiEqPrimeSet_nonempty hdvd') h0)
    by_cases hcop : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card
    · have h2pow : 2 ^ 3 ≤ 2 ^ ArithmeticFunction.cardFactors n :=
        Nat.pow_le_pow_right (by decide) hΩ3
      exact False.elim (hnot ((isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_two_coprime hsq hp'
        hdvd' h7 hS0 hcop).2 (by omega)))
    · obtain ⟨p, hp, hdvd, hflen⟩ := exists_castHom_ne_zero_le_one_of_not_forall_coprime hcop
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have hm_sq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨hm_odd.pos.ne'⟩
      have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn.pos.ne' hp hdvd
      have hm_7 : ∀ q : ℕ, q.Prime → q ∣ n / p → 7 ≤ q := fun q hq hqm ↦
        h7 q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hdvd))
      have hm_np : ¬ (n / p).Prime := fun hmp ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hdiv; omega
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
        · refine hnot (hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero hn hsq hp' hdvd'
            hp hdvd h7 hm_np (B := S₁ ++ [y])
            ⟨[], S₂, by simpa [List.append_assoc] using hS_eq.symm⟩
            (by simp [hS₁_len]; omega) ?_)
          change ((S₁ ++ [y]).filter b).length = 0
          rw [List.filter_append, List.filter_cons_of_neg (by simp [hby]), List.filter_nil,
            List.append_nil]; exact hS₁0
        · refine hnot (hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_filter_eq_zero hn hsq hp' hdvd'
            hp hdvd h7 hm_np (B := [y] ++ S₂) ⟨S₁, [], by simp [List.append_assoc, hS_eq]⟩
            (by simp [hS₂_len]; omega) ?_)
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
      have hS₁_ext_S : AddCommMonoid.IsCExtremalSeq (jacobiOneSet (n / p))
          (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) :=
        AddCommMonoid.isCExtremalSeq_iff.mpr
          ⟨by rw [weightedConsecZeroSumConst_jacobiOneSet hm_np hm_sq hm_7, List.length_map,
            hS₁_len]; omega,
            fun hinf ↦ hnot ((hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_dvd_prime hn hsq hp'
              hdvd' hp hdvd hS₁_dvd hinf).infix
              ⟨[], [y] ++ S₂, by simpa [List.append_assoc] using hS_eq.symm⟩)⟩
      have hS₂_ext_S : AddCommMonoid.IsCExtremalSeq (jacobiOneSet (n / p))
          (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) :=
        AddCommMonoid.isCExtremalSeq_iff.mpr
          ⟨by rw [weightedConsecZeroSumConst_jacobiOneSet hm_np hm_sq hm_7, List.length_map,
            hS₂_len]; omega,
            fun hinf ↦ hnot ((hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_dvd_prime hn hsq hp'
              hdvd' hp hdvd hS₂_dvd hinf).infix
              ⟨S₁ ++ [y], [], by simpa [List.append_assoc] using hS_eq.symm⟩)⟩
      exact ZMod.isCExtremalSeq_unitSet_of_coprime_div hn hp hdvd
        (coprime_div_of_squarefree hsq hdvd) hS_eq hy hS₁_dvd hS₂_dvd
        ((isCExtremalSeq_jacobiOneSet_iff_unitSet hm_sq hm_np hm_7).mp hS₁_ext_S)
        ((isCExtremalSeq_jacobiOneSet_iff_unitSet hm_sq hm_np hm_7).mp hS₂_ext_S)

end Papers.arxiv_2201_00127
