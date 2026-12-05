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

public import Papers.arxiv_2201_00127.JacobiWeights

import PaperLib.Combinatorics.Additive.WeightedZeroSum.QuadResidues
import PaperLib.Combinatorics.Additive.WeightedZeroSum.UnitExtremal

/-!
# Semiprime Jacobi-Relative Zero-Sum Constants and Extremal Sequences

Exact evaluation of the $L(n; p')$-weighted Davenport constant $D_{L(n; p')}(n) = 4$ and
weighted consecutive zero-sum constant $C_{L(n; p')}(n) = 6$, together with the complete
characterizations of $D$-extremal and $C$-extremal sequences for $L(n; p')$ when $n = p' q$ is a
product of two distinct primes at least $7$, and the explicit witness showing that the second
disjunct of Lemma 5.6 requires $p \ge 7$ even for $n = 35 = 5 \cdot 7$.

## Main declarations

* **Counterexample to the unguarded second disjunct of Lemma 5.6**:
  `not_isWeightedZeroSumSeq_jacobiEqPrimeSet_thirtyFive_triple`.
* **Semiprime zero-sum sufficiency and avoidance helpers**:
  `isWeightedZeroSumSeq_jacobiEqPrimeSet_of_card_filter`,
  `not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_left`,
  `not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_right`,
  `not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_odd`,
  `not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_split`.
* **Semiprime zero-sum constants**:
  `weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes`,
  `weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes`,
  `weightedDavenportConst_jacobiEqPrimeSet_mul_primes`,
  `weightedConsecZeroSumConst_jacobiEqPrimeSet_mul_primes`.
* **Semiprime $D$-extremal characterization and unit-weight constant comparison**:
  `isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff`,
  `isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff_dvd`,
  `weightedDavenportConst_unitSet_ne_jacobiEqPrimeSet_mul_primes`,
  `weightedConsecZeroSumConst_unitSet_ne_jacobiEqPrimeSet_mul_primes`.
* **Semiprime $C$-extremal characterization and composite benchmark**:
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff`,
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff_dvd`,
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_iff`,
  `semiprimeExtremal_seventySeven_witness`.

## Source correspondence

Sections 5, 6, 7, and 8 of `main.tex` (`arXiv:2201.00127`):
*  (Lemma 5.6, missing $p \ge 7$ in second disjunct) —
  `not_isWeightedZeroSumSeq_jacobiEqPrimeSet_thirtyFive_triple`.
*  (Theorem 5.9) —
  `weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes`,
  `weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes`,
  `weightedDavenportConst_jacobiEqPrimeSet_mul_primes`,
  `weightedConsecZeroSumConst_jacobiEqPrimeSet_mul_primes`.
*  (Theorem 6.6) —
  `isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff`,
  `isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff_dvd`.
* Remark 6.7 and Section 8 (, concluding remarks) —
  `weightedDavenportConst_unitSet_ne_jacobiEqPrimeSet_mul_primes`,
  `weightedConsecZeroSumConst_unitSet_ne_jacobiEqPrimeSet_mul_primes`.
*  (Theorem 7.3) —
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff`,
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff_dvd`,
  `isCExtremalSeq_jacobiEqPrimeSet_mul_primes_iff`.

## Formalization Notes

* **Lemma 5.6 omits $p \ge 7$ in its second disjunct**:
  Lemma 5.6 assumes only that $n$ is odd and squarefree, $p' \mid n$ is prime, every prime
  divisor of $n$ is coprime to at least two entries of $S$, and some prime divisor $p \mid n / p'$
  is coprime to at least three entries of $S$. Unlike Lemma 2.6 and Theorems
  5.8–7.3, the statement omits $p \ge 7$. At $n = 35 = 5 \cdot 7$, $p' = 7$, $p = 5 \mid 35 / 7$,
  and $S = [1, 1, 1]$, all standing and local hypotheses hold, yet $S$ projects modulo $5$ to
  $[1, 1, 1]$, which is not $Q_5$-weighted zero-sum, so $S$ is not $L(35; 7)$-weighted zero-sum
  (`not_isWeightedZeroSumSeq_jacobiEqPrimeSet_thirtyFive_triple`).
-/

public section

namespace Papers.arxiv_2201_00127

open ZMod AddCommMonoid
open scoped List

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

private lemma length_filter_eq_length_filter_bool {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length = ((L.map p).filter (· = true)).length
  | [] => rfl
  | x :: L => by have ih := length_filter_eq_length_filter_bool p L; cases h : p x <;> simp [h, ih]

private lemma perm_filter_append_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter (fun x ↦ !p x))
  | [] => List.Perm.nil
  | x :: L => by
    have ih := perm_filter_append_not p L
    cases h : p x with
    | false => simpa [List.filter, h] using (ih.cons x).trans List.perm_middle.symm
    | true => simpa [List.filter, h] using ih.cons x

private lemma infix_append_singleton_append {α : Type*} {S₁ S₂ W : List α} {y : α}
    (h : W <:+: S₁ ++ [y] ++ S₂) : W <:+: S₁ ∨ W <:+: S₂ ∨
      ∃ W₁ W₂ : List α, W = W₁ ++ [y] ++ W₂ ∧ W₁ <:+ S₁ ∧ W₂ <+: S₂ := by
  obtain ⟨L, R, hLR⟩ := h
  rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using hLR :
      (L ++ W) ++ R = S₁ ++ (y :: S₂)) with ⟨U, rfl, -⟩ | ⟨V, hLW, hyS₂⟩
  · exact Or.inl ⟨L, U, by simp [List.append_assoc]⟩
  · cases V with
    | nil => exact Or.inl ⟨L, [], by simpa using hLW⟩
    | cons z V' =>
      simp only [List.cons_append, List.cons.injEq] at hyS₂; obtain ⟨rfl, rfl⟩ := hyS₂
      rcases List.append_eq_append_iff.mp hLW with ⟨W₁, rfl, hW⟩ | ⟨L', rfl, hyV'⟩
      · exact Or.inr (Or.inr ⟨W₁, V', by simpa [List.append_assoc] using hW, ⟨L, rfl⟩, ⟨R, rfl⟩⟩)
      · cases L' with
        | nil => exact Or.inr (Or.inr ⟨[], V', by simpa using hyV'.symm, ⟨S₁, by simp⟩, ⟨R, rfl⟩⟩)
        | cons u L'' =>
          simp only [List.cons_append, List.cons.injEq] at hyV'; obtain ⟨-, rfl⟩ := hyV'
          exact Or.inr (Or.inl ⟨L'', R, by simp [List.append_assoc]⟩)

private lemma infix_pair_cases {α : Type*} {a b : α} {T : List α} (hT : T <:+: [a, b])
    (hTne : T ≠ []) : T = [a] ∨ T = [b] ∨ T = [a, b] := by
  obtain ⟨L, R, hLR⟩ := hT
  rcases L with _ | ⟨l₀, _ | ⟨l₁, L⟩⟩ <;> rcases T with _ | ⟨t₀, _ | ⟨t₁, T⟩⟩ <;> simp_all

private lemma infix_five_of_notMem_two_four {α : Type*} {a b c d e : α} {T : List α}
    (hT : T <:+: [a, b, c, d, e]) (hTne : T ≠ []) (hb : b ∉ T) (hd : d ∉ T) :
    T = [a] ∨ T = [c] ∨ T = [e] := by
  obtain ⟨L, R, hLR⟩ := hT
  rcases L with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, L⟩⟩⟩⟩⟩ <;>
    rcases T with _ | ⟨t₀, _ | ⟨t₁, T⟩⟩ <;> simp_all

private lemma bool_six_no_adj_three_false {b₀ b₁ b₂ b₃ b₄ b₅ : Bool}
    (h01 : !(b₀ && b₁)) (h23 : !(b₂ && b₃)) (h45 : !(b₄ && b₅)) :
    3 ≤ ([!b₀, !b₁, !b₂, !b₃, !b₄, !b₅].filter (· = true)).length := by
  revert b₀ b₁ b₂ b₃ b₄ b₅ h01 h23 h45; decide

private lemma bool_five_no_adj_of_lt_three {b₁ b₂ b₃ b₄ b₅ : Bool}
    (h12 : !(b₁ && b₂)) (h23 : !(b₂ && b₃)) (h34 : !(b₃ && b₄)) (h45 : !(b₄ && b₅))
    (hlt : ([!b₁, !b₂, !b₃, !b₄, !b₅].filter (· = true)).length < 3) :
    b₁ = true ∧ b₂ = false ∧ b₃ = true ∧ b₄ = false ∧ b₅ = true := by
  revert b₁ b₂ b₃ b₄ b₅ h12 h23 h34 h45 hlt; decide

private lemma bool_five_no_triple_of_le_one {c₁ c₂ c₃ c₄ c₅ : Bool}
    (h123 : !(c₁ && c₂ && c₃)) (h234 : !(c₂ && c₃ && c₄)) (h345 : !(c₃ && c₄ && c₅))
    (hle : ([!c₁, !c₂, !c₃, !c₄, !c₅].filter (· = true)).length ≤ 1) :
    c₃ = false ∧ c₁ = true ∧ c₂ = true ∧ c₄ = true ∧ c₅ = true := by
  revert c₁ c₂ c₃ c₄ c₅ h123 h234 h345 hle; decide


private lemma coprime_of_primes_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private lemma natCast_other_ne_zero {n p' q : ℕ} (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) :
    (q : ZMod n) ≠ 0 := fun h0 ↦ by
  have h1 : p' * q ≤ 1 * q := by
    simpa [hn] using Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q n).mp h0)
  have := Nat.le_of_mul_le_mul_right h1 hq.pos; have := hp'.two_le; omega

private lemma not_dvd_other_of_dvd_of_ne_zero {n p q : ℕ} (hn : n = p * q) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) {x : ZMod n} (hx0 : x ≠ 0) (hdvd : (p : ZMod n) ∣ x) :
    ¬ ((q : ZMod n) ∣ x) := fun hqdvd ↦ by
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder (coprime_of_primes_ne hp hq hne))
  have hfst : (e x).1 = 0 := by
    have hc : (RingHom.fst (ZMod p) (ZMod q)).comp e.toRingHom =
        ZMod.castHom ⟨q, hn⟩ (ZMod p) := RingHom.ext_zmod _ _
    change ((RingHom.fst (ZMod p) (ZMod q)).comp e.toRingHom) x = 0
    rw [hc]; exact (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x).mp hdvd
  have hsnd : (e x).2 = 0 := by
    have hc : (RingHom.snd (ZMod p) (ZMod q)).comp e.toRingHom =
        ZMod.castHom ⟨p, hn.trans (mul_comm p q)⟩ (ZMod q) := RingHom.ext_zmod _ _
    change ((RingHom.snd (ZMod p) (ZMod q)).comp e.toRingHom) x = 0
    rw [hc]; exact (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p, hn.trans (mul_comm p q)⟩ x).mp hqdvd
  exact hx0 (e.injective (by ext <;> simp [hfst, hsnd]))

private lemma coprime_val_iff_not_dvd {n p : ℕ} [NeZero n] (hp : p.Prime) (hdvd : p ∣ n)
    (x : ZMod n) : x.val.Coprime p ↔ ¬ ((p : ZMod n) ∣ x) := by
  have hcast : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x]; rw [map_natCast]
  rw [ZMod.natCast_dvd_iff_castHom_eq_zero hdvd, hcast, ZMod.natCast_eq_zero_iff,
    Nat.coprime_comm, hp.coprime_iff_not_dvd]

private lemma dvd_of_mem_filter_not_castHom {n p : ℕ} (hdvd : p ∣ n) {S : List (ZMod n)}
    {x : ZMod n} (hx : x ∈ S.filter (fun y ↦ !decide (ZMod.castHom hdvd (ZMod p) y ≠ 0))) :
    (p : ZMod n) ∣ x := by
  have h := (List.mem_filter.mp hx).2
  have hfb : decide (ZMod.castHom hdvd (ZMod p) x ≠ 0) = false := by
    cases hb : decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
    · rfl
    · exact absurd (hb ▸ h) (by decide)
  exact (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (not_not.mp (of_decide_eq_false hfb))

private lemma dvd_of_filter_castHom_eq_zero {n p : ℕ} (hdvd : p ∣ n) {S : List (ZMod n)}
    (h0 : (S.filter (fun y ↦ decide (ZMod.castHom hdvd (ZMod p) y ≠ 0))).length = 0) :
    ∀ x ∈ S, (p : ZMod n) ∣ x := fun x hx ↦ by
  have hfb : decide (ZMod.castHom hdvd (ZMod p) x ≠ 0) = false :=
    Bool.eq_false_iff.mpr fun htrue ↦ by
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter (p := fun y ↦ decide (ZMod.castHom hdvd (ZMod p) y ≠ 0)).mpr ⟨hx, htrue⟩))
      omega
  exact (ZMod.natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (not_not.mp (of_decide_eq_false hfb))

private lemma isWeightedZeroSumSeq_of_all_zero {m : ℕ} {A : Set (ZMod m)} (h1 : (1 : ZMod m) ∈ A)
    {T : List (ZMod m)} (hT : T ≠ []) (hz : ∀ x ∈ T, x = 0) :
    AddCommMonoid.IsWeightedZeroSumSeq A T :=
  AddCommMonoid.isWeightedZeroSumSeq_of_const_weight hT h1 (List.sum_eq_zero fun _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; simp [hz x hx])

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S : List (ZMod n)} :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') S ↔
      AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet q)
          (S.map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq (unitSet p')
          (S.map (ZMod.castHom ⟨q, hn⟩ (ZMod p'))) := by
  have hn_odd : Odd n := hn ▸ hp'_odd.mul hq_odd
  have hn_sq : Squarefree n :=
    hn ▸ (Nat.squarefree_mul (coprime_of_primes_ne hp' hq hne)).mpr ⟨hp'.squarefree, hq.squarefree⟩
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  have hm : n / p' ∣ n := Nat.div_dvd_of_dvd hp'_dvd
  have hdiv_eq : n / p' = q := by rw [hn, Nat.mul_div_cancel_left _ hp'.pos]
  rw [isWeightedZeroSumSeq_jacobiEqPrimeSet_iff hn_odd hn_sq hp' hp'_dvd (hm := hm),
    jacobiOneSet_prime_eq_unitSquareSet (hdiv_eq ▸ hq)]
  let e : ZMod (n / p') ≃+* ZMod q := ZMod.ringEquivCongr hdiv_eq
  have himg : (⇑e '' unitSquareSet (n / p')) = unitSquareSet q := by
    ext y; simp only [Set.mem_image, mem_unitSquareSet_iff_isUnit_and_isSquare]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ hxy ▸ ⟨hx1.map e.toRingHom, hx2.map e⟩, fun ⟨hy1, hy2⟩ ↦
      ⟨e.symm y, ⟨hy1.map e.symm.toRingHom, hy2.map e.symm⟩, e.apply_symm_apply y⟩⟩
  have hmap : (S.map (ZMod.castHom hm (ZMod (n / p')))).map ⇑e =
      S.map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ ↦
      RingHom.congr_fun (RingHom.ext_zmod (e.toRingHom.comp _) _) x
  rw [← RingEquiv.isWeightedZeroSumSeq_map_iff e, himg, hmap]

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {T : List (ZMod n)} (hTne : T ≠ [])
    (hdvd : ∀ x ∈ T, (p' : ZMod n) ∣ x)
    (hTq : AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet q)
      (T.map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') T :=
  (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mpr
    ⟨hTq, isWeightedZeroSumSeq_of_all_zero (one_mem_unitSet p') (by simpa using hTne) fun _ hy ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x).mp (hdvd x hx)⟩

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd_other {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {T : List (ZMod n)} (hTne : T ≠ [])
    (hdvd : ∀ x ∈ T, (q : ZMod n) ∣ x)
    (hTp' : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p')
      (T.map (ZMod.castHom ⟨q, hn⟩ (ZMod p')))) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') T :=
  (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mpr
    ⟨isWeightedZeroSumSeq_of_all_zero (one_mem_unitSquareSet q) (by simpa using hTne)
      fun _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ x).mp
          (hdvd x hx), hTp'⟩

private lemma isWeightedZeroSumSeq_unitSet_prime_map_of_two {n p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hdvd : p ∣ n) {S : List (ZMod n)}
    (h2 : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦
      ZMod.castHom hdvd (ZMod p) S[i] ≠ 0).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) (S.map (ZMod.castHom hdvd (ZMod p))) := by
  obtain ⟨i₀, -⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two h2)
  have hSne : S.map (ZMod.castHom hdvd (ZMod p)) ≠ [] := by
    simpa using List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt)
  rw [isWeightedZeroSumSeq_unitSet_prime_iff_card_filter hp hp_odd hSne,
    card_filter_fin_map (ZMod.castHom hdvd (ZMod p)) S (· ≠ 0)]
  exact Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two (by convert h2))

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_of_two_and_three_dvd_other {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S T : List (ZMod n)}
    (hne0 : ∀ x ∈ S, x ≠ 0) (hTS : ∀ x ∈ T, x ∈ S)
    (hT2 : 2 ≤ T.length) (hTdvd : ∀ x ∈ T, (q : ZMod n) ∣ x) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') T := by
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
  have hcard : 2 ≤ (Finset.univ.filter fun i : Fin T.length ↦ πp T[i] ≠ 0).card := by
    have hfilt : (Finset.univ.filter fun i : Fin T.length ↦ πp T[i] ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦
        mt (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ T[i]).mpr
          (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm
            (hne0 T[i] (hTS T[i] (List.getElem_mem i.2))) (hTdvd T[i] (List.getElem_mem i.2)))
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; exact hT2
  exact isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd_other hn hp' hq hne hp'_odd hq_odd
    hTne hTdvd (isWeightedZeroSumSeq_unitSet_prime_map_of_two hp' hp'_odd ⟨q, hn⟩ hcard)

private lemma not_hasWeightedZeroSumSubseq_unitSquareSet_of_forall_dvd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S T : List (ZMod n)}
    (hnot : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') S)
    (hTS : T <+ S) (hTdvd : ∀ x ∈ T, (p' : ZMod n) ∣ x) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSquareSet q)
        (T.map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) := by
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]; rintro ⟨U', hU'sub, hU'wzs⟩
  obtain ⟨U, hUsub, rfl⟩ := List.sublist_map_iff.mp hU'sub
  exact hnot (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨U, hUsub.trans hTS,
    isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd hn hp' hq hne hp'_odd hq_odd
      (fun h ↦ hU'wzs.ne_nil (by simp [h])) (fun x hx ↦ hTdvd x (hUsub.subset hx)) hU'wzs⟩)

private lemma not_hasWeightedZeroSumInfix_unitSquareSet_of_forall_dvd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S T : List (ZMod n)}
    (hnot : ¬ AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S)
    (hTS : T <:+: S) (hTdvd : ∀ x ∈ T, (p' : ZMod n) ∣ x) :
    ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet q)
        (T.map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) := by
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]; rintro ⟨U', hU'inf, hU'wzs⟩
  obtain ⟨U, hUinf, rfl⟩ := List.infix_map_iff.mp hU'inf
  exact hnot (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨U, hUinf.trans hTS,
    isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd hn hp' hq hne hp'_odd hq_odd
      (fun h ↦ hU'wzs.ne_nil (by simp [h])) (fun x hx ↦ hTdvd x (hUinf.sublist.subset hx)) hU'wzs⟩)

private lemma not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S : List (ZMod n)}
    (hnot : ¬ AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S)
    {a b : ZMod n} (hinf : [a, b] <:+: S) :
    let πq := ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)
    !(decide (πq a = 0) && decide (πq b = 0)) = true := by
  intro πq
  by_cases ha : πq a = 0 <;> by_cases hb : πq b = 0
  · have hne0 : ∀ x ∈ S, x ≠ 0 := fun x hx ↦
      AddCommMonoid.ne_zero_of_mem_of_not_hasWeightedZeroSumInfix
        (jacobiEqPrimeSet_nonempty ⟨q, hn⟩) hnot hx
    have hqdvd : ∀ z ∈ [a, b], (q : ZMod n) ∣ z := fun z hz ↦ by
      rw [ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ z]
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact List.mem_singleton.mp hz' ▸ hb
    exact absurd (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨[a, b], hinf,
      isWeightedZeroSumSeq_jacobiEqPrimeSet_of_two_and_three_dvd_other hn hp' hq hne hp'_odd
        hq_odd hne0 (fun _ hx ↦ hinf.subset hx) le_rfl hqdvd⟩) hnot
  all_goals simp [ha, hb]

private lemma not_triple_castHom_zero_of_not_hasWeightedZeroSumInfix {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {S : List (ZMod n)}
    (hnot : ¬ AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S)
    {a b c : ZMod n} (hinf : [a, b, c] <:+: S) :
    let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
    !(decide (πp a = 0) && decide (πp b = 0) && decide (πp c = 0)) = true := by
  intro πp
  by_cases ha : πp a = 0 <;> by_cases hb : πp b = 0 <;> by_cases hc : πp c = 0
  · have : NeZero q := ⟨hq.ne_zero⟩
    have hT_inf_q : AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet q)
        ([a, b, c].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) :=
      AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
        (unitSquareSet_nonempty q) (by
          rw [weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd, List.length_map]; simp)
    exact absurd hT_inf_q (not_hasWeightedZeroSumInfix_unitSquareSet_of_forall_dvd hn hp' hq hne
      hp'_odd hq_odd hnot hinf fun z hz ↦ by
        rw [ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ z]
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact hb
          · exact List.mem_singleton.mp hz'' ▸ hc)
  all_goals simp [ha, hb, hc]

/-! ### 1. Counterexample to Lemma 5.6 on $\mathbb{Z}/35\mathbb{Z}$ -/

/-- Counterexample showing that the second disjunct of Lemma 5.6 fails without $p \ge 7$:
for $n = 35 = 5 \cdot 7$, $p' = 7$, $p = 5 \mid 35 / 7$, and $S = [1, 1, 1]$ in
$\mathbb{Z}/35\mathbb{Z}$, all standing and local hypotheses of the lemma hold, yet
$S$ is not an $L(35; 7)$-weighted zero-sum sequence because its projection modulo $5$ is
$[1, 1, 1]$, which is not $Q_5$-weighted zero-sum. -/
theorem not_isWeightedZeroSumSeq_jacobiEqPrimeSet_thirtyFive_triple :
    Odd 35 ∧ Squarefree 35 ∧ Nat.Prime 7 ∧ 7 ∣ 35 ∧
      (∀ q : ℕ, q.Prime → q ∣ 35 →
        2 ≤ (Finset.univ.filter fun i : Fin ([1, 1, 1] : List (ZMod 35)).length ↦
          ([1, 1, 1] : List (ZMod 35))[i].val.Coprime q).card) ∧
      Nat.Prime 5 ∧ 5 ∣ 35 / 7 ∧
      3 ≤ (Finset.univ.filter fun i : Fin ([1, 1, 1] : List (ZMod 35)).length ↦
        ([1, 1, 1] : List (ZMod 35))[i].val.Coprime 5).card ∧
      ¬ AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet 35 7)
          ([1, 1, 1] : List (ZMod 35)) := by
  have hodd35 : Odd 35 := ⟨17, by norm_num⟩
  have hsq35 : Squarefree 35 :=
    (Nat.squarefree_mul (coprime_of_primes_ne (by decide) (by decide) (by decide))).mpr
      ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩
  have hp7 : Nat.Prime 7 := by decide
  have hdvd7 : 7 ∣ 35 := by decide
  have hall2 : ∀ q : ℕ, q.Prime → q ∣ 35 →
      2 ≤ (Finset.univ.filter fun i : Fin ([1, 1, 1] : List (ZMod 35)).length ↦
        ([1, 1, 1] : List (ZMod 35))[i].val.Coprime q).card := fun q hq hq35 ↦ by
    have hq57 : q = 5 ∨ q = 7 := (by decide : ∀ k ≤ 35, k.Prime → k ∣ 35 → k = 5 ∨ k = 7)
      q (Nat.le_of_dvd (by decide) hq35) hq hq35
    rcases hq57 with rfl | rfl <;> decide
  refine ⟨hodd35, hsq35, hp7, hdvd7, hall2, by decide, by decide, by decide, ?_⟩
  rw [isWeightedZeroSumSeq_jacobiEqPrimeSet_iff hodd35 hsq35 hp7 hdvd7 (hm := by decide),
    jacobiOneSet_prime_eq_unitSquareSet (by decide)]
  rintro ⟨h5, -⟩
  have hmap : ([1, 1, 1] : List (ZMod 35)).map (ZMod.castHom (by decide : 35 / 7 ∣ 35) (ZMod 5)) =
      ([1, 1, 1] : List (ZMod 5)) := by simp [map_one]
  exact not_isWeightedZeroSumSeq_unitSquareSet_five_triple (hmap ▸ h5)

/-! ### 2. Semiprime zero-sum sufficiency, avoidance helpers, and constants (Theorem 5.9) -/

/-- When $n = p' q$ is a product of distinct primes with $p'$ odd and $7 \le q$, any sequence $S$
in $\mathbb{Z}/n\mathbb{Z}$ with at least $2$ entries having nonzero projection modulo $p'$ and at
least $3$ entries having nonzero projection modulo $q$ is an $L(n; p')$-weighted zero-sum
sequence. -/
theorem isWeightedZeroSumSeq_jacobiEqPrimeSet_of_card_filter {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) {S : List (ZMod n)}
    (hp'_card : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦
      ZMod.castHom ⟨q, hn⟩ (ZMod p') S[i] ≠ 0).card)
    (hq_card : 3 ≤ (Finset.univ.filter fun i : Fin S.length ↦
      ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q) S[i] ≠ 0).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') S := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  rw [isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd]
  refine ⟨isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero_card hq hq7 ?_,
    isWeightedZeroSumSeq_unitSet_prime_map_of_two hp' hp'_odd ⟨q, hn⟩ (by convert hp'_card)⟩
  rw [card_filter_fin_map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)) S (· ≠ 0)]
  convert hq_card

private lemma isWeightedZeroSumSeq_jacobiEqPrimeSet_of_filter_castHom {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) {S : List (ZMod n)}
    (hp'2 : 2 ≤ (S.filter (fun x ↦ decide (ZMod.castHom ⟨q, hn⟩ (ZMod p') x ≠ 0))).length)
    (hq3 : 3 ≤ (S.filter (fun x ↦
      decide (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q) x ≠ 0))).length) :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') S :=
  isWeightedZeroSumSeq_jacobiEqPrimeSet_of_card_filter hn hp' hq hne hp'_odd hq7
    (by rw [card_filter_fin_getElem_eq_length_filter
        (fun x ↦ ZMod.castHom ⟨q, hn⟩ (ZMod p') x ≠ 0)]; exact hp'2)
    (by rw [card_filter_fin_getElem_eq_length_filter
        (fun x ↦ ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q) x ≠ 0)]; exact hq3)

/-- Avoidance for the first $D$-extremal semiprime form: if $n = p' q$ with $p', q$ distinct odd
primes, $[x_1, x_2]$ maps modulo $q$ to a $D$-extremal sequence for $Q_q$, and $x_3 \ne 0$ is a
multiple of $q$, then $[x_1, x_2, x_3]$ has no $L(n; p')$-weighted zero-sum subsequence. -/
theorem not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_left {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {x₁ x₂ x₃ : ZMod n}
    (hext : AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
      ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))
    (hx₃_dvd : (q : ZMod n) ∣ x₃) (hx₃_ne : x₃ ≠ 0) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') [x₁, x₂, x₃] := by
  let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
  let πq := ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)
  have hnot_ext := (AddCommMonoid.isDExtremalSeq_iff.mp hext).2
  have hx₃_p : πp x₃ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₃).mpr
    (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm hx₃_ne hx₃_dvd)
  have hx₃_q : πq x₃ = 0 :=
    (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ x₃).mp hx₃_dvd
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]; rintro ⟨T, hTsub, hTwzs⟩
  obtain ⟨hTq, hTp⟩ :=
    (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mp hTwzs
  rw [show ([x₁, x₂, x₃] : List (ZMod n)) = [x₁, x₂] ++ [x₃] from rfl] at hTsub
  obtain ⟨L₁, L₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hTsub
  rcases List.sublist_singleton.mp hsub₂ with rfl | rfl
  · exact hnot_ext (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr
      ⟨L₁.map πq, hsub₁.map πq, by simpa using hTq⟩)
  · rcases eq_or_ne L₁ [] with rfl | hL₁ne
    · rw [List.nil_append, List.map_singleton, AddCommMonoid.isWeightedZeroSumSeq_singleton_iff]
        at hTp
      obtain ⟨a, ha, hax⟩ := hTp
      exact hp'.ne_one (zero_mem_unitSet_iff.mp
        ((show a * πp x₃ = 0 by rw [← smul_eq_mul]; exact hax) ▸
          mul_mem_unitSet ha ((mem_unitSet_prime_iff hp').mpr hx₃_p)))
    · have hfilt : (L₁.map πq ++ [πq x₃]).filter (· ≠ 0) = L₁.map πq := by
        rw [List.filter_append, hx₃_q, List.filter_cons_of_neg (by simp), List.filter_nil,
          List.append_nil]
        exact List.filter_eq_self.mpr fun z hz ↦ by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact decide_eq_true (AddCommMonoid.IsDExtremalSeq.ne_zero_of_mem hext
            (unitSquareSet_nonempty q) (List.mem_map_of_mem (hsub₁.subset hy)))
      have hne_f : ((L₁ ++ [x₃]).map πq).filter (· ≠ 0) ≠ [] := by
        rw [List.map_append, List.map_singleton, hfilt]; simpa using hL₁ne
      exact hnot_ext (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨L₁.map πq, hsub₁.map πq, by
        rw [← hfilt, ← List.map_singleton, ← List.map_append]
        exact (AddCommMonoid.isWeightedZeroSumSeq_filter_ne_zero_iff
          (unitSquareSet_nonempty q) hne_f).mpr hTq⟩)

/-- Avoidance for the second $D$-extremal semiprime form: if $n = p' q$ with $p', q$ distinct odd
primes, $p' \nmid x_1$, $p' \mid x_2, x_3$, and $[x_2, x_3]$ maps modulo $q$ to a $D$-extremal
sequence for $Q_q$, then $[x_1, x_2, x_3]$ has no $L(n; p')$-weighted zero-sum subsequence. -/
theorem not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_right {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {x₁ x₂ x₃ : ZMod n}
    (hx₁ : ¬ ((p' : ZMod n) ∣ x₁)) (hx₂ : (p' : ZMod n) ∣ x₂) (hx₃ : (p' : ZMod n) ∣ x₃)
    (hext : AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
      ([x₂, x₃].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') [x₁, x₂, x₃] := by
  let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
  let πq := ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)
  have hx₁_p : πp x₁ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₁).mpr hx₁
  have hx₂_p : πp x₂ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₂).mp hx₂
  have hx₃_p : πp x₃ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₃).mp hx₃
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]; rintro ⟨T, hTsub, hTwzs⟩
  obtain ⟨hTq, hTp⟩ :=
    (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mp hTwzs
  rcases List.sublist_cons_iff.mp hTsub with hsub | ⟨l₁, rfl, hsub⟩
  · exact (AddCommMonoid.isDExtremalSeq_iff.mp hext).2
      (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨T.map πq, hsub.map πq, hTq⟩)
  · have hfilt : ((x₁ :: l₁).map πp).filter (· ≠ 0) = [πp x₁] := by
      rw [List.map_cons, List.filter_cons_of_pos (by simp [hx₁_p])]
      have hnil : (l₁.map πp).filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        rcases List.mem_cons.mp (hsub.subset hy) with rfl | hy'
        · simp [hx₂_p]
        · simp [List.mem_singleton.mp hy', hx₃_p]
      rw [hnil]
    rw [isWeightedZeroSumSeq_unitSet_prime_iff hp' hp'_odd (by simp), hfilt] at hTp
    exact hTp rfl

/-- Avoidance for the first $C$-extremal semiprime form: if $n = p' q$ with $p', q$ distinct odd
primes, $x_1, x_3, x_5$ are nonzero multiples of $q$, and $[x_2, x_4]$ maps modulo $q$ to a
$C$-extremal sequence for $Q_q$, then $[x_1, x_2, x_3, x_4, x_5]$ has no $L(n; p')$-weighted
zero-sum infix. -/
theorem not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_odd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {x₁ x₂ x₃ x₄ x₅ : ZMod n}
    (hx₁_dvd : (q : ZMod n) ∣ x₁) (hx₁_ne : x₁ ≠ 0)
    (hx₃_dvd : (q : ZMod n) ∣ x₃) (hx₃_ne : x₃ ≠ 0)
    (hx₅_dvd : (q : ZMod n) ∣ x₅) (hx₅_ne : x₅ ≠ 0)
    (hext : AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
      ([x₂, x₄].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) :
    ¬ AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') [x₁, x₂, x₃, x₄, x₅] := by
  let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
  let πq := ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)
  have hextD := (isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hq hq_odd).mpr hext
  have hx₂_q : πq x₂ ≠ 0 := AddCommMonoid.IsCExtremalSeq.ne_zero_of_mem hext
    (unitSquareSet_nonempty q) (by simp [πq])
  have hx₄_q : πq x₄ ≠ 0 := AddCommMonoid.IsCExtremalSeq.ne_zero_of_mem hext
    (unitSquareSet_nonempty q) (by simp [πq])
  have hodd_p_ne : ∀ y : ZMod n, (q : ZMod n) ∣ y → y ≠ 0 → πp y ≠ 0 := fun y hy hy0 ↦
    mt (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ y).mpr
      (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm hy0 hy)
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]; rintro ⟨T, hTinf, hTwzs⟩
  obtain ⟨hTq, hTp⟩ :=
    (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mp hTwzs
  by_cases hF : (T.map πq).filter (· ≠ 0) = []
  · have hnot_mem : ∀ y ∈ [x₂, x₄], y ∉ T := fun y hy hyT ↦ by
      have hne0 : πq y ≠ 0 := by rcases List.mem_cons.mp hy with rfl | hy' <;>
        [exact hx₂_q; exact List.mem_singleton.mp hy' ▸ hx₄_q]
      have hm : πq y ∈ (T.map πq).filter (· ≠ 0) :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem hyT, decide_eq_true hne0⟩
      rw [hF] at hm; simp at hm
    have hsing_not : ∀ {y : ZMod n}, πp y ≠ 0 →
        ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet p') [πp y] := fun {y} hy h ↦ by
      rw [isWeightedZeroSumSeq_unitSet_prime_iff hp' hp'_odd (List.cons_ne_nil _ _)] at h
      simp [hy] at h
    rcases infix_five_of_notMem_two_four hTinf hTwzs.ne_nil
        (hnot_mem x₂ (by simp)) (hnot_mem x₄ (by simp)) with rfl | rfl | rfl
    · exact hsing_not (hodd_p_ne x₁ hx₁_dvd hx₁_ne) hTp
    · exact hsing_not (hodd_p_ne x₃ hx₃_dvd hx₃_ne) hTp
    · exact hsing_not (hodd_p_ne x₅ hx₅_dvd hx₅_ne) hTp
  · have hFq := (AddCommMonoid.isWeightedZeroSumSeq_filter_ne_zero_iff
      (unitSquareSet_nonempty q) hF).mpr hTq
    have hSfilt : ([x₁, x₂, x₃, x₄, x₅].map πq).filter (· ≠ 0) = [πq x₂, πq x₄] := by
      have hx₁_q : πq x₁ = 0 :=
        (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ x₁).mp hx₁_dvd
      have hx₃_q : πq x₃ = 0 :=
        (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ x₃).mp hx₃_dvd
      have hx₅_q : πq x₅ = 0 :=
        (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨p', hn.trans (mul_comm p' q)⟩ x₅).mp hx₅_dvd
      simp [hx₁_q, hx₂_q, hx₃_q, hx₄_q, hx₅_q]
    have hFsub : (T.map πq).filter (· ≠ 0) <+ [x₂, x₄].map πq := by
      rw [List.map_cons, List.map_singleton, ← hSfilt]; exact (hTinf.sublist.map πq).filter _
    exact (AddCommMonoid.isDExtremalSeq_iff.mp hextD).2
      (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨(T.map πq).filter (· ≠ 0), hFsub, hFq⟩)

/-- Avoidance for the second $C$-extremal semiprime form: if $n = p' q$ with $p', q$ distinct odd
primes, $p' \nmid x_3$, $p' \mid x_1, x_2, x_4, x_5$, and both $[x_1, x_2]$ and $[x_4, x_5]$ map
modulo $q$ to $C$-extremal sequences for $Q_q$, then $[x_1, x_2, x_3, x_4, x_5]$ has no
$L(n; p')$-weighted zero-sum infix. -/
theorem not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_split {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq_odd : Odd q) {x₁ x₂ x₃ x₄ x₅ : ZMod n}
    (hx₃ : ¬ ((p' : ZMod n) ∣ x₃)) (hx₁ : (p' : ZMod n) ∣ x₁) (hx₂ : (p' : ZMod n) ∣ x₂)
    (hx₄ : (p' : ZMod n) ∣ x₄) (hx₅ : (p' : ZMod n) ∣ x₅)
    (hext₁ : AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
      ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))
    (hext₂ : AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
      ([x₄, x₅].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) :
    ¬ AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') [x₁, x₂, x₃, x₄, x₅] := by
  let πp := ZMod.castHom ⟨q, hn⟩ (ZMod p')
  let πq := ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)
  have hx₃_p : πp x₃ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₃).mpr hx₃
  have hx₁_p : πp x₁ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₁).mp hx₁
  have hx₂_p : πp x₂ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₂).mp hx₂
  have hx₄_p : πp x₄ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₄).mp hx₄
  have hx₅_p : πp x₅ = 0 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨q, hn⟩ x₅).mp hx₅
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]; rintro ⟨T, hTinf, hTwzs⟩
  obtain ⟨hTq, hTp⟩ :=
    (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne hp'_odd hq_odd).mp hTwzs
  rw [show ([x₁, x₂, x₃, x₄, x₅] : List (ZMod n)) = [x₁, x₂] ++ [x₃] ++ [x₄, x₅] from rfl]
    at hTinf
  rcases infix_append_singleton_append hTinf with h₁ | h₂ | ⟨W₁, W₂, rfl, hW₁, hW₂⟩
  · exact (AddCommMonoid.isCExtremalSeq_iff.mp hext₁).2
      (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨T.map πq, h₁.map πq, hTq⟩)
  · exact (AddCommMonoid.isCExtremalSeq_iff.mp hext₂).2
      (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨T.map πq, h₂.map πq, hTq⟩)
  · have hW₁0 : (W₁.map πp).filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp (hW₁.subset hx) with rfl | hx' <;>
        [simp [hx₁_p]; simp [List.mem_singleton.mp hx', hx₂_p]]
    have hW₂0 : (W₂.map πp).filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp (hW₂.subset hx) with rfl | hx' <;>
        [simp [hx₄_p]; simp [List.mem_singleton.mp hx', hx₅_p]]
    have hfilt : ((W₁ ++ [x₃] ++ W₂).map πp).filter (· ≠ 0) = [πp x₃] := by
      simp only [List.map_append, List.map_singleton, List.filter_append, hW₁0, hW₂0,
        List.nil_append, List.append_nil]
      rw [List.filter_cons_of_pos (by simp [hx₃_p]), List.filter_nil]
    rw [isWeightedZeroSumSeq_unitSet_prime_iff hp' hp'_odd (by simp), hfilt] at hTp
    exact hTp rfl

private lemma exists_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_four {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) {S : List (ZMod n)} (hSlen : S.length = 4) :
    AddCommMonoid.HasWeightedZeroSumSubseq (jacobiEqPrimeSet n p') S := by
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  let πp := ZMod.castHom hp'_dvd (ZMod p')
  let πq := ZMod.castHom hq_dvd (ZMod q)
  by_contra hnot
  have hne0 : ∀ x ∈ S, x ≠ 0 := fun x hx ↦
    AddCommMonoid.ne_zero_of_mem_of_not_hasWeightedZeroSumSubseq (jacobiEqPrimeSet_nonempty hp'_dvd)
      hnot hx
  let bq : ZMod n → Bool := fun x ↦ decide (πq x = 0)
  by_cases hq2 : 2 ≤ (S.filter bq).length
  · exact hnot (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨S.filter bq, List.filter_sublist,
      isWeightedZeroSumSeq_jacobiEqPrimeSet_of_two_and_three_dvd_other hn hp' hq hne hp'_odd
        hq_odd hne0 (fun _ hx ↦ List.filter_sublist.subset hx) hq2
        (fun x hx ↦ (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x).mpr
          (of_decide_eq_true (List.mem_filter.mp hx).2))⟩)
  · have hq3 : 3 ≤ (S.filter (fun x ↦ decide (πq x ≠ 0))).length := by
      have hsum := length_eq_length_filter_add bq S
      have hfeq : S.filter (fun x ↦ decide (πq x ≠ 0)) = S.filter (fun x ↦ !bq x) :=
        List.filter_congr fun x _ ↦ by simp [bq]
      rw [hfeq]; omega
    let bp : ZMod n → Bool := fun x ↦ decide (πp x ≠ 0)
    by_cases hp2 : 2 ≤ (S.filter bp).length
    · exact hnot (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_filter_castHom hn hp' hq hne
        hp'_odd hq7 hp2 hq3).hasWeightedZeroSumSubseq
    · let T := S.filter (fun x ↦ !bp x)
      have hTlen : 3 ≤ T.length := by
        have hsum := length_eq_length_filter_add bp S; dsimp [T]; omega
      have : NeZero q := ⟨hq.ne_zero⟩
      exact not_hasWeightedZeroSumSubseq_unitSquareSet_of_forall_dvd hn hp' hq hne hp'_odd hq_odd
        hnot List.filter_sublist (fun _ hx ↦ dvd_of_mem_filter_not_castHom hp'_dvd hx)
        (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
          (unitSquareSet_nonempty q) (by
            rw [weightedDavenportConst_unitSquareSet_prime hq hq_odd, List.length_map]
            exact hTlen))

private lemma exists_hasWeightedZeroSumInfix_jacobiEqPrimeSet_six {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) {S : List (ZMod n)} (hSlen : S.length = 6) :
    AddCommMonoid.HasWeightedZeroSumInfix (jacobiEqPrimeSet n p') S := by
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  let πp := ZMod.castHom hp'_dvd (ZMod p')
  let πq := ZMod.castHom hq_dvd (ZMod q)
  by_contra hnot
  rcases S with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hSlen
  let bp : ZMod n → Bool := fun x ↦ decide (πp x ≠ 0)
  by_cases hp2 : 2 ≤ ([x₀, x₁, x₂, x₃, x₄, x₅].filter bp).length
  · have hq3 : 3 ≤ ([x₀, x₁, x₂, x₃, x₄, x₅].filter (fun x ↦ decide (πq x ≠ 0))).length := by
      have hfeq : (fun x : ZMod n ↦ decide (πq x ≠ 0)) = (fun x ↦ !decide (πq x = 0)) :=
        funext fun x ↦ by simp [decide_not]
      rw [hfeq, length_filter_eq_length_filter_bool]
      exact bool_six_no_adj_three_false
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[], [x₂, x₃, x₄, x₅], rfl⟩)
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₀, x₁], [x₄, x₅], rfl⟩)
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₀, x₁, x₂, x₃], [], rfl⟩)
    exact hnot (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_filter_castHom hn hp' hq hne
      hp'_odd hq7 hp2 hq3).hasWeightedZeroSumInfix
  · have hsplit_le : ([x₀, x₁, x₂].filter bp).length + ([x₃, x₄, x₅].filter bp).length ≤ 1 := by
      have h1 : ([x₀, x₁, x₂, x₃, x₄, x₅].filter bp).length ≤ 1 := by omega
      rwa [show ([x₀, x₁, x₂, x₃, x₄, x₅] : List (ZMod n)) = [x₀, x₁, x₂] ++ [x₃, x₄, x₅] from rfl,
        List.filter_append, List.length_append] at h1
    have hex_blk : ∃ T : List (ZMod n), T <:+: [x₀, x₁, x₂, x₃, x₄, x₅] ∧ T.length = 3 ∧
        ∀ x ∈ T, (p' : ZMod n) ∣ x := by
      by_cases hleft : ([x₀, x₁, x₂].filter bp).length = 0
      · exact ⟨[x₀, x₁, x₂], ⟨[], [x₃, x₄, x₅], rfl⟩, rfl,
          dvd_of_filter_castHom_eq_zero hp'_dvd hleft⟩
      · have hright : ([x₃, x₄, x₅].filter bp).length = 0 := by omega
        exact ⟨[x₃, x₄, x₅], ⟨[x₀, x₁, x₂], [], rfl⟩, rfl,
          dvd_of_filter_castHom_eq_zero hp'_dvd hright⟩
    obtain ⟨T, hTinf, hTlen, hTdvd⟩ := hex_blk
    have : NeZero q := ⟨hq.ne_zero⟩
    exact not_hasWeightedZeroSumInfix_unitSquareSet_of_forall_dvd hn hp' hq hne hp'_odd hq_odd
      hnot hTinf hTdvd (AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
        (unitSquareSet_nonempty q)
        (by rw [weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd, List.length_map, hTlen]))

/-- Factored evaluation of the $L(n; p')$-weighted Davenport constant on a semiprime $n = p' q$
with $p'$ odd, $q$ prime, $p' \ne q$, and $7 \le q$: $D_{L(n; p')}(n) = 4$. -/
theorem weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiEqPrimeSet n p') = 4 := by
  have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hp'.ne_zero hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  refine (AddCommMonoid.weightedDavenportConst_eq_iff (jacobiEqPrimeSet_nonempty ⟨q, hn⟩)).mpr
    ⟨by decide, fun _ hSlen ↦
      exists_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_four hn hp' hq hne hp'_odd hq7 hSlen, ?_⟩
  obtain ⟨y, hy, hnot⟩ :=
    AddCommMonoid.exists_not_hasWeightedZeroSumSubseq_of_lt_weightedDavenportConst
      (M := ZMod q) (A := unitSquareSet q) (k := 2)
      (by rw [weightedDavenportConst_unitSquareSet_prime hq hq_odd]; decide)
  obtain ⟨y₁, y₂, rfl⟩ := List.length_eq_two.mp hy
  obtain ⟨x₁, hx₁⟩ := ZMod.castHom_surjective hq_dvd y₁
  obtain ⟨x₂, hx₂⟩ := ZMod.castHom_surjective hq_dvd y₂
  have hext : AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
      ([x₁, x₂].map (ZMod.castHom hq_dvd (ZMod q))) := by
    rw [AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSquareSet_prime hq hq_odd]
    exact ⟨rfl, by simpa [hx₁, hx₂] using hnot⟩
  exact ⟨[x₁, x₂, (q : ZMod n)], rfl,
    not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_left hn hp' hq hne
      hp'_odd hq_odd hext dvd_rfl (natCast_other_ne_zero hn hp' hq)⟩

/-- Factored evaluation of the $L(n; p')$-weighted consecutive zero-sum constant on a semiprime
$n = p' q$ with $p'$ odd, $q$ prime, $p' \ne q$, and $7 \le q$: $C_{L(n; p')}(n) = 6$. -/
theorem weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'_odd : Odd p') (hq7 : 7 ≤ q) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiEqPrimeSet n p') = 6 := by
  have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hp'.ne_zero hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  refine (AddCommMonoid.weightedConsecZeroSumConst_eq_iff (jacobiEqPrimeSet_nonempty ⟨q, hn⟩)).mpr
    ⟨by decide, fun _ hSlen ↦
      exists_hasWeightedZeroSumInfix_jacobiEqPrimeSet_six hn hp' hq hne hp'_odd hq7 hSlen, ?_⟩
  obtain ⟨y, hy, hnot⟩ :=
    AddCommMonoid.exists_not_hasWeightedZeroSumInfix_of_lt_weightedConsecZeroSumConst
      (M := ZMod q) (A := unitSquareSet q) (k := 2)
      (by rw [weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd]; decide)
  obtain ⟨y₁, y₂, rfl⟩ := List.length_eq_two.mp hy
  obtain ⟨x₂, hx₂⟩ := ZMod.castHom_surjective hq_dvd y₁
  obtain ⟨x₄, hx₄⟩ := ZMod.castHom_surjective hq_dvd y₂
  have hext : AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
      ([x₂, x₄].map (ZMod.castHom hq_dvd (ZMod q))) := by
    rw [AddCommMonoid.isCExtremalSeq_iff, weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd]
    exact ⟨rfl, by simpa [hx₂, hx₄] using hnot⟩
  have hq_ne := natCast_other_ne_zero hn hp' hq
  exact ⟨[(q : ZMod n), x₂, (q : ZMod n), x₄, (q : ZMod n)], rfl,
    not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_odd hn hp' hq hne
      hp'_odd hq_odd dvd_rfl hq_ne dvd_rfl hq_ne dvd_rfl hq_ne hext⟩

/-- Exact $L(n; p)$-weighted Davenport constant for a product $n = q_1 q_2$ of two distinct primes
at least $7$ and a prime divisor $p \mid n$: $D_{L(n; p)}(n) = 4$. -/
theorem weightedDavenportConst_jacobiEqPrimeSet_mul_primes {n p q₁ q₂ : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ n) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hq₁7 : 7 ≤ q₁) (hq₂7 : 7 ≤ q₂) (hn : n = q₁ * q₂) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiEqPrimeSet n p) = 4 := by
  rcases hp.dvd_mul.mp (hn ▸ hp_dvd) with h1 | h2
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1
    exact weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp hq₂ hne
      (hp.odd_of_ne_two (by omega)) hq₂7
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2
    exact weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes
      (hn.trans (mul_comm q₁ p)) hp hq₁ hne.symm (hp.odd_of_ne_two (by omega)) hq₁7

/-- Exact $L(n; p)$-weighted consecutive zero-sum constant for a product $n = q_1 q_2$ of two
distinct primes at least $7$ and a prime divisor $p \mid n$: $C_{L(n; p)}(n) = 6$. -/
theorem weightedConsecZeroSumConst_jacobiEqPrimeSet_mul_primes {n p q₁ q₂ : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ n) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hq₁7 : 7 ≤ q₁) (hq₂7 : 7 ≤ q₂) (hn : n = q₁ * q₂) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiEqPrimeSet n p) = 6 := by
  rcases hp.dvd_mul.mp (hn ▸ hp_dvd) with h1 | h2
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1
    exact weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp hq₂ hne
      (hp.odd_of_ne_two (by omega)) hq₂7
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2
    exact weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes
      (hn.trans (mul_comm q₁ p)) hp hq₁ hne.symm (hp.odd_of_ne_two (by omega)) hq₁7

/-! ### 3. Semiprime $D$-extremal sequences and constant comparison (Theorem 6.6 & Remark 6.7) -/

/-- Modular-divisibility characterization of $D$-extremal sequences for $L(n; p')$ when
$n = p' q$ is a product of two distinct primes at least $7$: $S$ is $D$-extremal for $L(n; p')$ if
and only if $S$ is a permutation of a triple $[x_1, x_2, x_3]$ where either $[x_1, x_2]$ reduces
modulo $q$ to a $D$-extremal sequence for $Q_q$ and $x_3$ is a nonzero multiple of $q$, or $x_1$ is
the unique entry of $[x_1, x_2, x_3]$ not divisible by $p'$ and $[x_2, x_3]$ reduces modulo $q$ to
a $D$-extremal sequence for $Q_q$. -/
theorem isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff_dvd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet n p') S ↔
      ∃ x₁ x₂ x₃ : ZMod n, S.Perm [x₁, x₂, x₃] ∧
        ((AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
            ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
            (q : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∨
          (¬ ((p' : ZMod n) ∣ x₁) ∧ (p' : ZMod n) ∣ x₂ ∧ (p' : ZMod n) ∣ x₃ ∧
            AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
              ([x₂, x₃].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))) := by
  have hp'_odd : Odd p' := hp'.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  let πp := ZMod.castHom hp'_dvd (ZMod p')
  let πq := ZMod.castHom hq_dvd (ZMod q)
  refine ⟨fun hext ↦ ?_, ?_⟩
  · have : NeZero q := ⟨hq.ne_zero⟩
    rw [AddCommMonoid.isDExtremalSeq_iff,
      weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7] at hext
    obtain ⟨hlen, hnot⟩ := hext
    have hS3 : S.length = 3 := by omega
    have hne0 : ∀ x ∈ S, x ≠ 0 := fun x hx ↦
      AddCommMonoid.ne_zero_of_mem_of_not_hasWeightedZeroSumSubseq
        (jacobiEqPrimeSet_nonempty hp'_dvd) hnot hx
    let bp : ZMod n → Bool := fun x ↦ decide (πp x ≠ 0)
    have hperm_p := perm_filter_append_not bp S
    have hlen_p := length_eq_length_filter_add bp S
    by_cases hp0 : (S.filter bp).length = 0
    · exact absurd (AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
        (unitSquareSet_nonempty q)
        (by rw [weightedDavenportConst_unitSquareSet_prime hq hq_odd, List.length_map]; omega))
        (not_hasWeightedZeroSumSubseq_unitSquareSet_of_forall_dvd hn hp' hq hne hp'_odd hq_odd
          hnot (List.Sublist.refl S) (dvd_of_filter_castHom_eq_zero hp'_dvd hp0))
    · by_cases hp1 : (S.filter bp).length = 1
      · obtain ⟨x₁, hx₁_eq⟩ := List.length_eq_one_iff.mp hp1
        have hx₁_mem : x₁ ∈ S.filter bp := hx₁_eq ▸ List.mem_singleton_self x₁
        have hx₁_ndvd : ¬ ((p' : ZMod n) ∣ x₁) :=
          mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₁).mp
            (of_decide_eq_true (List.mem_filter.mp hx₁_mem).2)
        obtain ⟨x₂, x₃, hx23_eq⟩ := List.length_eq_two.mp
          (by omega : (S.filter (fun x ↦ !bp x)).length = 2)
        have hx₂_dvd := dvd_of_mem_filter_not_castHom hp'_dvd (hx23_eq ▸ List.mem_cons_self)
        have hx₃_dvd := dvd_of_mem_filter_not_castHom hp'_dvd
          (hx23_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hperm : S.Perm [x₁, x₂, x₃] := by simpa [hx₁_eq, hx23_eq] using hperm_p
        have hnot_q := not_hasWeightedZeroSumSubseq_unitSquareSet_of_forall_dvd hn hp' hq hne
          hp'_odd hq_odd (mt hperm.symm.hasWeightedZeroSumSubseq_iff_of_perm.mp hnot)
          (List.sublist_cons_self x₁ [x₂, x₃]) fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hx₂_dvd
            · exact List.mem_singleton.mp hx' ▸ hx₃_dvd
        refine ⟨x₁, x₂, x₃, hperm, Or.inr ⟨hx₁_ndvd, hx₂_dvd, hx₃_dvd, ?_⟩⟩
        rw [AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSquareSet_prime hq hq_odd]
        exact ⟨rfl, hnot_q⟩
      · have hp2 : 2 ≤ (S.filter bp).length := by omega
        let bq : ZMod n → Bool := fun x ↦ decide (πq x = 0)
        have hperm_q := perm_filter_append_not bq S
        have hlen_q := length_eq_length_filter_add bq S
        by_cases hq2 : 2 ≤ (S.filter bq).length
        · exact absurd (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr
            ⟨S.filter bq, List.filter_sublist,
              isWeightedZeroSumSeq_jacobiEqPrimeSet_of_two_and_three_dvd_other hn hp' hq hne
                hp'_odd hq_odd hne0 (fun _ hx ↦ List.filter_sublist.subset hx) hq2
                (fun x hx ↦ (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x).mpr
                  (of_decide_eq_true (List.mem_filter.mp hx).2))⟩) hnot
        · by_cases hq0 : (S.filter bq).length = 0
          · have hq3 : 3 ≤ (S.filter (fun x ↦ decide (πq x ≠ 0))).length := by
              have hfeq : S.filter (fun x ↦ decide (πq x ≠ 0)) = S.filter (fun x ↦ !bq x) :=
                List.filter_congr fun x _ ↦ by simp [bq]
              rw [hfeq]; omega
            exact absurd (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_filter_castHom hn hp' hq hne
              hp'_odd hq7 hp2 hq3).hasWeightedZeroSumSubseq hnot
          · have hq1 : (S.filter bq).length = 1 := by omega
            obtain ⟨x₃, hx₃_eq⟩ := List.length_eq_one_iff.mp hq1
            have hx₃_mem : x₃ ∈ S.filter bq := hx₃_eq ▸ List.mem_singleton_self x₃
            have hx₃_dvd : (q : ZMod n) ∣ x₃ :=
              (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x₃).mpr
                (of_decide_eq_true (List.mem_filter.mp hx₃_mem).2)
            obtain ⟨x₁, x₂, hx12_eq⟩ := List.length_eq_two.mp
              (by omega : (S.filter (fun x ↦ !bq x)).length = 2)
            have hperm : S.Perm [x₁, x₂, x₃] := by
              simpa [hx₃_eq, hx12_eq] using (hperm_q.trans List.perm_append_comm)
            have hx₃_ne : x₃ ≠ 0 := hne0 x₃ (hperm.mem_iff.mpr (by simp))
            have hx₃_p : πp x₃ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₃).mpr
              (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm
                hx₃_ne hx₃_dvd)
            have hnot_q : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSquareSet q)
                ([x₁, x₂].map πq) := by
              rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]; rintro ⟨U', hU'sub, hU'wzs⟩
              obtain ⟨U, hUsub, rfl⟩ := List.sublist_map_iff.mp hU'sub
              have hUne : U ≠ [] := fun h ↦ hU'wzs.ne_nil (by simp [h])
              by_cases hUdvd_all : ∀ x ∈ U, (p' : ZMod n) ∣ x
              · exact hnot ((AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr
                  ⟨U, hUsub.trans (List.sublist_append_of_sublist_left
                      (List.Sublist.refl [x₁, x₂])),
                    isWeightedZeroSumSeq_jacobiEqPrimeSet_of_forall_dvd hn hp' hq hne
                      hp'_odd hq_odd hUne hUdvd_all hU'wzs⟩).perm hperm.symm)
              · push Not at hUdvd_all
                obtain ⟨u, huU, hu_ndvd⟩ := hUdvd_all
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp huU
                have hk_lt : k < (U ++ [x₃]).length := Nat.lt_trans hk (by simp)
                have hk1 : (⟨k, hk_lt⟩ : Fin (U ++ [x₃]).length) ≠ ⟨U.length, by simp⟩ :=
                  fun h ↦ by have := congrArg Fin.val h; simp at this; omega
                have huk_p : πp ((U ++ [x₃])[k]'hk_lt) ≠ 0 := by
                  rw [List.getElem_append_left hk]
                  exact mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd _).mpr hu_ndvd
                have hcard_p : 2 ≤ (Finset.univ.filter fun i : Fin (U ++ [x₃]).length ↦
                    πp (U ++ [x₃])[i] ≠ 0).card :=
                  Finset.one_lt_card.mpr ⟨⟨k, hk_lt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk_p⟩, ⟨U.length, by simp⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx₃_p⟩, hk1⟩
                have hTq : AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet q)
                    ((U ++ [x₃]).map πq) := by
                  rw [List.map_append, List.map_singleton,
                    (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x₃).mp hx₃_dvd]
                  exact hU'wzs.append_singleton_zero (unitSquareSet_nonempty q)
                have hUwzs := (isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne
                  hp'_odd hq_odd).mpr ⟨hTq,
                  isWeightedZeroSumSeq_unitSet_prime_map_of_two hp' hp'_odd hp'_dvd hcard_p⟩
                have hsub_all : U ++ [x₃] <+ [x₁, x₂, x₃] := by
                  simpa [List.append_assoc] using hUsub.append (List.Sublist.refl [x₃])
                exact hnot ((AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr
                  ⟨U ++ [x₃], hsub_all, hUwzs⟩).perm hperm.symm)
            refine ⟨x₁, x₂, x₃, hperm, Or.inl ⟨?_, hx₃_dvd, hx₃_ne⟩⟩
            rw [AddCommMonoid.isDExtremalSeq_iff,
              weightedDavenportConst_unitSquareSet_prime hq hq_odd]
            exact ⟨rfl, hnot_q⟩
  · rintro ⟨x₁, x₂, x₃, hperm, ⟨hext12, hx₃_dvd, hx₃_ne⟩ | ⟨hx₁, hx₂, hx₃, hext23⟩⟩
    all_goals
      rw [hperm.isDExtremalSeq_iff, AddCommMonoid.isDExtremalSeq_iff,
        weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7]
    · exact ⟨rfl, not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_left hn hp' hq hne
        hp'_odd hq_odd hext12 hx₃_dvd hx₃_ne⟩
    · exact ⟨rfl, not_hasWeightedZeroSumSubseq_jacobiEqPrimeSet_of_dExtremal_right hn hp' hq hne
        hp'_odd hq_odd hx₁ hx₂ hx₃ hext23⟩

/-- Complete characterization of $D$-extremal sequences for $L(n; p')$ when $n = p' q$ is a
product of two distinct primes at least $7$ (coprimality-with-$p'$ form). -/
theorem isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet n p') S ↔
      ∃ x₁ x₂ x₃ : ZMod n, S.Perm [x₁, x₂, x₃] ∧
        ((AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
            ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
            (q : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∨
          (x₁.val.Coprime p' ∧ ¬ x₂.val.Coprime p' ∧ ¬ x₃.val.Coprime p' ∧
            AddCommMonoid.IsDExtremalSeq (unitSquareSet q)
              ([x₂, x₃].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))) := by
  have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hp'.ne_zero hq.ne_zero⟩
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  rw [isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff_dvd hn hp' hq hne hp'7 hq7]
  refine exists_congr fun x₁ ↦ exists_congr fun x₂ ↦ exists_congr fun x₃ ↦
    and_congr_right fun _ ↦ or_congr_right ?_
  rw [coprime_val_iff_not_dvd hp' hp'_dvd x₁, coprime_val_iff_not_dvd hp' hp'_dvd x₂,
    coprime_val_iff_not_dvd hp' hp'_dvd x₃, not_not, not_not]

/-- Separation of $D_{U(n)}(n) = 3$ and $D_{L(n; p')}(n) = 4$ when $n = p' q$ is a product of two
distinct primes at least $7$. -/
theorem weightedDavenportConst_unitSet_ne_jacobiEqPrimeSet_mul_primes {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) = 3 ∧
      AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiEqPrimeSet n p') = 4 ∧
      AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) ≠
        AddCommMonoid.weightedDavenportConst (ZMod n) (jacobiEqPrimeSet n p') := by
  have hp'_odd : Odd p' := hp'.odd_of_ne_two (by omega)
  have hcf : ArithmeticFunction.cardFactors n = 2 := by
    rw [hn, ArithmeticFunction.cardFactors_mul hp'.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp', ArithmeticFunction.cardFactors_apply_prime hq]
  have hU : AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) = 3 := by
    rw [weightedDavenportConst_unitSet (hn ▸ hp'_odd.mul (hq.odd_of_ne_two (by omega))), hcf]
  have hL := weightedDavenportConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7
  exact ⟨hU, hL, by rw [hU, hL]; decide⟩

/-- Separation of $C_{U(n)}(n) = 4$ and $C_{L(n; p')}(n) = 6$ when $n = p' q$ is a product of two
distinct primes at least $7$. -/
theorem weightedConsecZeroSumConst_unitSet_ne_jacobiEqPrimeSet_mul_primes {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) = 4 ∧
      AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiEqPrimeSet n p') = 6 ∧
      AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) ≠
        AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (jacobiEqPrimeSet n p') := by
  have hp'_odd : Odd p' := hp'.odd_of_ne_two (by omega)
  have hcf : ArithmeticFunction.cardFactors n = 2 := by
    rw [hn, ArithmeticFunction.cardFactors_mul hp'.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp', ArithmeticFunction.cardFactors_apply_prime hq]
  have hU : AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) = 4 := by
    rw [weightedConsecZeroSumConst_unitSet (hn ▸ hp'_odd.mul (hq.odd_of_ne_two (by omega))), hcf]
    rfl
  have hL := weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7
  exact ⟨hU, hL, by rw [hU, hL]; decide⟩

/-! ### 4. Semiprime $C$-extremal sequences (Theorem 7.3) and composite benchmark on $n = 77$ -/

/-- Modular-divisibility characterization of $5$-element $C$-extremal sequences for $L(n; p')$ when
$n = p' q$ is a product of two distinct primes at least $7$. -/
theorem isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff_dvd {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) {x₁ x₂ x₃ x₄ x₅ : ZMod n} :
    AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet n p') [x₁, x₂, x₃, x₄, x₅] ↔
      ((((q : ZMod n) ∣ x₁ ∧ x₁ ≠ 0) ∧ ((q : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∧
          ((q : ZMod n) ∣ x₅ ∧ x₅ ≠ 0) ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₂, x₄].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) ∨
        ((¬ ((p' : ZMod n) ∣ x₃) ∧ (p' : ZMod n) ∣ x₁ ∧ (p' : ZMod n) ∣ x₂ ∧
            (p' : ZMod n) ∣ x₄ ∧ (p' : ZMod n) ∣ x₅) ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₄, x₅].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))) := by
  have hp'_odd : Odd p' := hp'.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  have hq_dvd : q ∣ n := ⟨p', hn.trans (mul_comm p' q)⟩
  let πp := ZMod.castHom hp'_dvd (ZMod p')
  let πq := ZMod.castHom hq_dvd (ZMod q)
  refine ⟨fun hext ↦ ?_, ?_⟩
  · have : NeZero q := ⟨hq.ne_zero⟩
    rw [AddCommMonoid.isCExtremalSeq_iff,
      weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7]
      at hext
    obtain ⟨-, hnot⟩ := hext
    have hne0 : ∀ x ∈ [x₁, x₂, x₃, x₄, x₅], x ≠ 0 := fun x hx ↦
      AddCommMonoid.ne_zero_of_mem_of_not_hasWeightedZeroSumInfix
        (jacobiEqPrimeSet_nonempty hp'_dvd) hnot hx
    let bp : ZMod n → Bool := fun x ↦ decide (πp x ≠ 0)
    by_cases hp2 : 2 ≤ ([x₁, x₂, x₃, x₄, x₅].filter bp).length
    · have hq_lt3 : ([x₁, x₂, x₃, x₄, x₅].filter (fun x ↦ decide (πq x ≠ 0))).length < 3 := by
        by_contra! hq3
        exact hnot (isWeightedZeroSumSeq_jacobiEqPrimeSet_of_filter_castHom hn hp' hq hne
          hp'_odd hq7 hp2 hq3).hasWeightedZeroSumInfix
      have hblt : ([!decide (πq x₁ = 0), !decide (πq x₂ = 0), !decide (πq x₃ = 0),
          !decide (πq x₄ = 0), !decide (πq x₅ = 0)].filter (· = true)).length < 3 := by
        have hfeq : (fun x : ZMod n ↦ decide (πq x ≠ 0)) = (fun x ↦ !decide (πq x = 0)) :=
          funext fun x ↦ by simp [decide_not]
        rwa [hfeq, length_filter_eq_length_filter_bool] at hq_lt3
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := bool_five_no_adj_of_lt_three
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[], [x₃, x₄, x₅], rfl⟩)
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₁], [x₄, x₅], rfl⟩)
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₁, x₂], [x₅], rfl⟩)
        (not_pair_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₁, x₂, x₃], [], rfl⟩) hblt
      have hx₁_q : πq x₁ = 0 := of_decide_eq_true hb1
      have hx₂_q : πq x₂ ≠ 0 := of_decide_eq_false hb2
      have hx₃_q : πq x₃ = 0 := of_decide_eq_true hb3
      have hx₄_q : πq x₄ ≠ 0 := of_decide_eq_false hb4
      have hx₅_q : πq x₅ = 0 := of_decide_eq_true hb5
      have hx₁_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x₁).mpr hx₁_q
      have hx₃_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x₃).mpr hx₃_q
      have hx₅_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hq_dvd x₅).mpr hx₅_q
      have hx₁0 : x₁ ≠ 0 := hne0 x₁ (by simp)
      have hx₃0 : x₃ ≠ 0 := hne0 x₃ (by simp)
      have hx₅0 : x₅ ≠ 0 := hne0 x₅ (by simp)
      have hnot_24 : ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet q)
          ([x₂, x₄].map πq) := by
        rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]; rintro ⟨T', hT'inf, hT'wzs⟩
        have hnot_sing : ∀ {y : ZMod n}, πq y ≠ 0 →
            ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet q) [πq y] := fun {y} hy h ↦ by
          rw [AddCommMonoid.isWeightedZeroSumSeq_singleton_iff] at h
          obtain ⟨a, ha, hax⟩ := h
          exact hq.ne_one (zero_mem_unitSet_iff.mp
            ((show a * πq y = 0 by rw [← smul_eq_mul]; exact hax) ▸ mul_mem_unitSet
              (unitSquareSet_subset_unitSet q ha) ((mem_unitSet_prime_iff hq).mpr hy)))
        have hT'eq : T' = [πq x₂, πq x₄] := by
          rcases infix_pair_cases (by simpa using hT'inf) hT'wzs.ne_nil with rfl | rfl | rfl
          · exact absurd hT'wzs (hnot_sing hx₂_q)
          · exact absurd hT'wzs (hnot_sing hx₄_q)
          · rfl
        have hfilt24 : ([x₁, x₂, x₃, x₄, x₅].map πq).filter (· ≠ 0) = [πq x₂, πq x₄] := by
          simp [hx₁_q, hx₂_q, hx₃_q, hx₄_q, hx₅_q]
        have hSq : AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet q)
            ([x₁, x₂, x₃, x₄, x₅].map πq) := by
          have hne_f : ([x₁, x₂, x₃, x₄, x₅].map πq).filter (· ≠ 0) ≠ [] := by
            rw [hfilt24]; exact List.cons_ne_nil _ _
          rw [← AddCommMonoid.isWeightedZeroSumSeq_filter_ne_zero_iff (unitSquareSet_nonempty q)
            hne_f, hfilt24]
          exact hT'eq ▸ hT'wzs
        have hSp : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p')
            ([x₁, x₂, x₃, x₄, x₅].map πp) := by
          have hx₁_p : πp x₁ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₁).mpr
            (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm
              hx₁0 hx₁_dvd)
          have hx₃_p : πp x₃ ≠ 0 := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₃).mpr
            (not_dvd_other_of_dvd_of_ne_zero (hn.trans (mul_comm p' q)) hq hp' hne.symm
              hx₃0 hx₃_dvd)
          exact isWeightedZeroSumSeq_unitSet_prime_map_of_two hp' hp'_odd hp'_dvd
            (Finset.one_lt_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁_p⟩,
              2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₃_p⟩, fun h ↦ by
                have hv : (0 : ℕ) = 2 := congrArg Fin.val h; exact absurd hv (by decide)⟩)
        exact hnot ((isWeightedZeroSumSeq_jacobiEqPrimeSet_mul_primes_iff hn hp' hq hne
          hp'_odd hq_odd).mpr ⟨hSq, hSp⟩).hasWeightedZeroSumInfix
      refine Or.inl ⟨⟨hx₁_dvd, hx₁0⟩, ⟨hx₃_dvd, hx₃0⟩, ⟨hx₅_dvd, hx₅0⟩, ?_⟩
      rw [AddCommMonoid.isCExtremalSeq_iff,
        weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd]
      exact ⟨rfl, hnot_24⟩
    · have hcle : ([!decide (πp x₁ = 0), !decide (πp x₂ = 0), !decide (πp x₃ = 0),
          !decide (πp x₄ = 0), !decide (πp x₅ = 0)].filter (· = true)).length ≤ 1 := by
        have h1 : ([x₁, x₂, x₃, x₄, x₅].filter bp).length ≤ 1 := by omega
        have hfeq : bp = (fun x ↦ !decide (πp x = 0)) := funext fun x ↦ by simp [bp, decide_not]
        rwa [hfeq, length_filter_eq_length_filter_bool] at h1
      obtain ⟨hc3, hc1, hc2, hc4, hc5⟩ := bool_five_no_triple_of_le_one
        (not_triple_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[], [x₄, x₅], rfl⟩)
        (not_triple_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₁], [x₅], rfl⟩)
        (not_triple_castHom_zero_of_not_hasWeightedZeroSumInfix hn hp' hq hne hp'_odd hq_odd hnot
          ⟨[x₁, x₂], [], rfl⟩) hcle
      have hx₃_ndvd := mt (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₃).mp
        (of_decide_eq_false hc3)
      have hx₁_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₁).mpr (of_decide_eq_true hc1)
      have hx₂_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₂).mpr (of_decide_eq_true hc2)
      have hx₄_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₄).mpr (of_decide_eq_true hc4)
      have hx₅_dvd := (ZMod.natCast_dvd_iff_castHom_eq_zero hp'_dvd x₅).mpr (of_decide_eq_true hc5)
      have hnot_pair : ∀ {a b : ZMod n}, [a, b] <:+: [x₁, x₂, x₃, x₄, x₅] →
          (p' : ZMod n) ∣ a → (p' : ZMod n) ∣ b →
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q) ([a, b].map πq) := fun hinf ha hb ↦ by
        rw [AddCommMonoid.isCExtremalSeq_iff,
          weightedConsecZeroSumConst_unitSquareSet_prime hq hq_odd]
        exact ⟨rfl, not_hasWeightedZeroSumInfix_unitSquareSet_of_forall_dvd hn hp' hq hne
          hp'_odd hq_odd hnot hinf fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'; exacts [ha, List.mem_singleton.mp hz' ▸ hb]⟩
      exact Or.inr ⟨⟨hx₃_ndvd, hx₁_dvd, hx₂_dvd, hx₄_dvd, hx₅_dvd⟩,
        hnot_pair ⟨[], [x₃, x₄, x₅], rfl⟩ hx₁_dvd hx₂_dvd,
        hnot_pair ⟨[x₁, x₂, x₃], [], rfl⟩ hx₄_dvd hx₅_dvd⟩
  · rintro (⟨⟨hx₁_d, hx₁_ne⟩, ⟨hx₃_d, hx₃_ne⟩, ⟨hx₅_d, hx₅_ne⟩, hext24⟩ |
        ⟨⟨hx₃, hx₁, hx₂, hx₄, hx₅⟩, hext12, hext45⟩)
    all_goals
      rw [AddCommMonoid.isCExtremalSeq_iff,
        weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7]
    · exact ⟨rfl, not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_odd hn hp' hq hne
        hp'_odd hq_odd hx₁_d hx₁_ne hx₃_d hx₃_ne hx₅_d hx₅_ne hext24⟩
    · exact ⟨rfl, not_hasWeightedZeroSumInfix_jacobiEqPrimeSet_of_cExtremal_split hn hp' hq hne
        hp'_odd hq_odd hx₃ hx₁ hx₂ hx₄ hx₅ hext12 hext45⟩

/-- Exact $5$-element characterization of $C$-extremal sequences for $L(n; p')$ when $n = p' q$
is a product of two distinct primes at least $7$ (coprimality-with-$p'$ form). -/
theorem isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) {x₁ x₂ x₃ x₄ x₅ : ZMod n} :
    AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet n p') [x₁, x₂, x₃, x₄, x₅] ↔
      ((((q : ZMod n) ∣ x₁ ∧ x₁ ≠ 0) ∧ ((q : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∧
          ((q : ZMod n) ∣ x₅ ∧ x₅ ≠ 0) ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₂, x₄].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) ∨
        ((x₃.val.Coprime p' ∧ ¬ x₁.val.Coprime p' ∧ ¬ x₂.val.Coprime p' ∧
            ¬ x₄.val.Coprime p' ∧ ¬ x₅.val.Coprime p') ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
          AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
            ([x₄, x₅].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))) := by
  have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hp'.ne_zero hq.ne_zero⟩
  have hp'_dvd : p' ∣ n := ⟨q, hn⟩
  rw [isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff_dvd hn hp' hq hne hp'7 hq7]
  refine or_congr_right (and_congr_left fun _ ↦ ?_)
  rw [coprime_val_iff_not_dvd hp' hp'_dvd x₃, coprime_val_iff_not_dvd hp' hp'_dvd x₁,
    coprime_val_iff_not_dvd hp' hp'_dvd x₂, coprime_val_iff_not_dvd hp' hp'_dvd x₄,
    coprime_val_iff_not_dvd hp' hp'_dvd x₅, not_not, not_not, not_not, not_not]

/-- Arbitrary-list characterization of $C$-extremal sequences for $L(n; p')$ when $n = p' q$ is a
product of two distinct primes at least $7$. -/
theorem isCExtremalSeq_jacobiEqPrimeSet_mul_primes_iff {n p' q : ℕ}
    (hn : n = p' * q) (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q)
    (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q) {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet n p') S ↔
      ∃ x₁ x₂ x₃ x₄ x₅ : ZMod n, S = [x₁, x₂, x₃, x₄, x₅] ∧
        ((((q : ZMod n) ∣ x₁ ∧ x₁ ≠ 0) ∧ ((q : ZMod n) ∣ x₃ ∧ x₃ ≠ 0) ∧
            ((q : ZMod n) ∣ x₅ ∧ x₅ ≠ 0) ∧
            AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
              ([x₂, x₄].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q)))) ∨
          ((x₃.val.Coprime p' ∧ ¬ x₁.val.Coprime p' ∧ ¬ x₂.val.Coprime p' ∧
              ¬ x₄.val.Coprime p' ∧ ¬ x₅.val.Coprime p') ∧
            AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
              ([x₁, x₂].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))) ∧
            AddCommMonoid.IsCExtremalSeq (unitSquareSet q)
              ([x₄, x₅].map (ZMod.castHom ⟨p', hn.trans (mul_comm p' q)⟩ (ZMod q))))) := by
  have hp'_odd : Odd p' := hp'.odd_of_ne_two (by omega)
  refine ⟨fun hS ↦ ?_, fun ⟨x₁, x₂, x₃, x₄, x₅, hSeq, hcond⟩ ↦ ?_⟩
  · have hlen := (AddCommMonoid.isCExtremalSeq_iff.mp hS).1
    rw [weightedConsecZeroSumConst_jacobiEqPrimeSet_of_eq_mul_primes hn hp' hq hne hp'_odd hq7]
      at hlen
    rcases S with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨x₁, x₂, x₃, x₄, x₅, rfl,
      (isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff hn hp' hq hne hp'7 hq7).mp hS⟩
  · subst hSeq
    exact (isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff hn hp' hq hne hp'7 hq7).mpr hcond

/-- Non-degenerate composite benchmark on $n = 77 = 7 \cdot 11$ ($p' = 7, q = 11$):
exhibits the constant separations $D_{U(77)}(77) = 3 \ne 4 = D_{L(77; 7)}(77)$ and
$C_{U(77)}(77) = 4 \ne 6 = C_{L(77; 7)}(77)$, together with explicit $D$-extremal triples and
$C$-extremal quintuples of both structural forms, as well as a non-extremal quintuple. -/
theorem semiprimeExtremal_seventySeven_witness :
    AddCommMonoid.weightedDavenportConst (ZMod 77) (unitSet 77) = 3 ∧
      AddCommMonoid.weightedDavenportConst (ZMod 77) (jacobiEqPrimeSet 77 7) = 4 ∧
      AddCommMonoid.weightedConsecZeroSumConst (ZMod 77) (unitSet 77) = 4 ∧
      AddCommMonoid.weightedConsecZeroSumConst (ZMod 77) (jacobiEqPrimeSet 77 7) = 6 ∧
      AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 77 7) ([1, 1, 11] : List (ZMod 77)) ∧
      AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 77 7) ([1, 56, 56] : List (ZMod 77)) ∧
      AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
        ([11, 1, 11, 1, 11] : List (ZMod 77)) ∧
      AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
        ([56, 56, 1, 56, 56] : List (ZMod 77)) ∧
      ¬ AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
          ([11, 11, 1, 1, 1] : List (ZMod 77)) := by
  have hn : (77 : ℕ) = 7 * 11 := by norm_num
  have hp7 : Nat.Prime 7 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hne : (7 : ℕ) ≠ 11 := by decide
  have hodd11 : Odd 11 := ⟨5, rfl⟩
  have h11D : AddCommMonoid.IsDExtremalSeq (unitSquareSet 11) ([1, 1] : List (ZMod 11)) :=
    (isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three hq11 hodd11 (rfl : 11 % 4 = 3)).mpr
      ⟨1, 1, rfl, Or.inl ⟨one_mem_unitSquareSet 11, one_mem_unitSquareSet 11⟩⟩
  have h11C : AddCommMonoid.IsCExtremalSeq (unitSquareSet 11) ([1, 1] : List (ZMod 11)) :=
    (isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hq11 hodd11).mp h11D
  have hmap_11 : ([1, 1] : List (ZMod 77)).map
      (ZMod.castHom ⟨7, hn.trans (mul_comm 7 11)⟩ (ZMod 11)) = ([1, 1] : List (ZMod 11)) := by
    simp [map_one]
  have hmap_56 : ([56, 56] : List (ZMod 77)).map
      (ZMod.castHom ⟨7, hn.trans (mul_comm 7 11)⟩ (ZMod 11)) = ([1, 1] : List (ZMod 11)) := by
    have h56 : ZMod.castHom ⟨7, hn.trans (mul_comm 7 11)⟩ (ZMod 11) (56 : ZMod 77) =
        (1 : ZMod 11) := by rw [map_ofNat]; decide
    simp [h56]
  obtain ⟨hDU, hDL, -⟩ := weightedDavenportConst_unitSet_ne_jacobiEqPrimeSet_mul_primes
    hn hp7 hq11 hne (by decide) (by decide)
  obtain ⟨hCU, hCL, -⟩ := weightedConsecZeroSumConst_unitSet_ne_jacobiEqPrimeSet_mul_primes
    hn hp7 hq11 hne (by decide) (by decide)
  have hD1 : AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 77 7) ([1, 1, 11] : List (ZMod 77)) :=
    (isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff hn hp7 hq11 hne (by decide) (by decide)).mpr
      ⟨1, 1, 11, List.Perm.rfl, Or.inl ⟨hmap_11 ▸ h11D, dvd_rfl, by decide⟩⟩
  have hD2 : AddCommMonoid.IsDExtremalSeq (jacobiEqPrimeSet 77 7) ([1, 56, 56] : List (ZMod 77)) :=
    (isDExtremalSeq_jacobiEqPrimeSet_mul_primes_iff hn hp7 hq11 hne (by decide) (by decide)).mpr
      ⟨1, 56, 56, List.Perm.rfl, Or.inr ⟨by decide, by decide, by decide, hmap_56 ▸ h11D⟩⟩
  have hC1 : AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
      ([11, 1, 11, 1, 11] : List (ZMod 77)) :=
    (isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff hn hp7 hq11 hne (by decide)
      (by decide)).mpr (Or.inl ⟨⟨dvd_rfl, by decide⟩, ⟨dvd_rfl, by decide⟩, ⟨dvd_rfl, by decide⟩,
        hmap_11 ▸ h11C⟩)
  have hC2 : AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
      ([56, 56, 1, 56, 56] : List (ZMod 77)) :=
    (isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff hn hp7 hq11 hne (by decide)
      (by decide)).mpr (Or.inr ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
        hmap_56 ▸ h11C, hmap_56 ▸ h11C⟩)
  have hnotC : ¬ AddCommMonoid.IsCExtremalSeq (jacobiEqPrimeSet 77 7)
      ([11, 11, 1, 1, 1] : List (ZMod 77)) := by
    rw [isCExtremalSeq_jacobiEqPrimeSet_mul_primes_five_iff hn hp7 hq11 hne (by decide) (by decide)]
    rintro (⟨-, -, h5, -⟩ | ⟨hcop, -⟩)
    · have h1 := (ZMod.natCast_dvd_iff_castHom_eq_zero ⟨7, hn.trans (mul_comm 7 11)⟩
        (1 : ZMod 77)).mp h5.1
      rw [map_one] at h1
      exact absurd h1 (by decide)
    · exact hcop.2.1 (by decide)
  exact ⟨hDU, hDL, hCU, hCL, hD1, hD2, hC1, hC2, hnotC⟩

end Papers.arxiv_2201_00127
