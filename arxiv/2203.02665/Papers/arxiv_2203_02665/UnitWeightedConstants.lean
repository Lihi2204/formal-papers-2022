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

public import PaperLib.Combinatorics.Additive.ModularWeights
public import Papers.arxiv_2203_02665.WeightedConstants

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Unit-Weighted Constants of $\mathbb Z_n$ (`arXiv:2203.02665`, Sections 3–4)

This module formalizes Sections 3 and 4 of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665`), proving
`C(ℤ₂^a) = 2^a`, `C(G) = |G|` for all finite abelian groups `G`, `C_{U(n)}(n) = 2^{Ω(n)}`,
`D(ℤ₂^a) = a + 1`, and `D_{U(n)}(n) = Ω(n) + 1` under standard Lean axioms.

## Main declarations

- **Unweighted consecutive zero-sum constants (Theorems 3.1–3.2)**:
  `weightedConsecZeroSum_pow_zmod_two`, `weightedConsecZeroSum_zmod_pow_zmod_two`,
  `weightedConsecZeroSum_eq_card_of_addCommGroup`.
- **Consecutive binary orthogonality & set-intersection lemmas (Lemmas 3.4–3.5)**:
  `exists_consec_ones_dotProduct_eq_zero`, `exists_consec_finset_even_inter`.
- **CRT & prime-power criteria and `C_{U(n)}(n)` (Observation 3.6, Lemma 3.7, Theorem 3.8)**:
  `isWeightedZeroSum_unitPowSet_one_iff_primeFactors`,
  `isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow`,
  `weightedConsecZeroSum_unitPowSet_one`.
- **Binary Davenport constant & `D_{U(n)}(n)` (Theorem 4.1, Lemmas 4.2–4.3, Theorem 4.4)**:
  `weightedDavenport_pow_zmod_two`, `weightedDavenport_zmod_pow_zmod_two`,
  `exists_ne_zero_dotProduct_eq_zero`, `exists_nonempty_finset_even_inter`,
  `weightedDavenport_unitPowSet_one`.

## Source correspondence

Corresponds to `main.tex`, Sections 3–4:
- Section 3 (Theorems 3.1–3.2 `\label{c2a}` `\label{cab}`, Remark 3.3, Lemmas 3.4–3.5
  `\label{gricv}` `\label{gric}`, Observation 3.6 `\label{obs}`, Lemma 3.7 `\label{gri}`,
  Theorem 3.8 `\label{cun}`, lines 195–264):
  `weightedConsecZeroSum_pow_zmod_two`, `weightedConsecZeroSum_eq_card_of_addCommGroup`,
  `exists_consec_ones_dotProduct_eq_zero`, `exists_consec_finset_even_inter`,
  `isWeightedZeroSum_unitPowSet_one_iff_primeFactors`,
  `isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow`,
  `weightedConsecZeroSum_unitPowSet_one`.
- Section 4 (Theorem 4.1 `\label{d2a}`, Lemmas 4.2–4.3 `\label{griv}` `\label{grif}`,
  Theorem 4.4 `\label{dun}`, lines 281–327):
  `weightedDavenport_pow_zmod_two`, `exists_ne_zero_dotProduct_eq_zero`,
  `exists_nonempty_finset_even_inter`, `weightedDavenport_unitPowSet_one`.

## Formalization notes

In Lemma 3.5 (`\label{gric}`), the proof via Lemma 3.4 produces a non-empty contiguous interval
`Y`; `exists_consec_finset_even_inter` includes `Y.Nonempty` as used in Theorem 3.8.
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

section Helpers

private def finSuccAddEquiv (a : ℕ) : (Fin a → ZMod 2) × ZMod 2 ≃+ (Fin (a + 1) → ZMod 2) where
  toFun p := Fin.cons p.2 p.1
  invFun f := (fun i ↦ f i.succ, f 0)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma card_le_weightedConsecZeroSum_pi_fin :
    ∀ {k : ℕ} (M : Fin k → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)],
      (∀ i, Nat.card (M i) ≤ Module.weightedConsecZeroSum ℤ (M i) {1}) →
      Nat.card (∀ i, M i) ≤ Module.weightedConsecZeroSum ℤ (∀ i, M i) {1}
  | 0, M, _, _, _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff.mpr
      ⟨fun i ↦ Fin.elim0 i, fun f ↦ funext fun i ↦ Fin.elim0 i⟩]
    exact Module.one_le_weightedConsecZeroSum ℤ _ (Set.singleton_nonempty 1)
  | k + 1, M, _, _, hM => by
    let eqv : M 0 × (∀ i : Fin k, M i.succ) ≃+ (∀ i : Fin (k + 1), M i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun _ _ ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Nat.card_congr eqv.toEquiv, Nat.card_prod,
      ← Module.weightedConsecZeroSum_congr_addEquiv eqv]
    exact (Nat.mul_le_mul (hM 0)
      (card_le_weightedConsecZeroSum_pi_fin (fun i ↦ M i.succ) (fun i ↦ hM i.succ))).trans
      weightedConsecZeroSum_prod_same_ge_mul

private lemma sum_ofFn_take_drop {M : Type*} {m : ℕ} (f : Fin m → M)
    {p q : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) :
    ((List.ofFn f).drop p).take (q - p) =
      (List.finRange (q - p)).map (fun k ↦ f ⟨p + k.1, by omega⟩) := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro n hn₁ hn₂
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hn₁
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_map,
      List.getElem_finRange]
    rfl

private lemma sum_map_finRange_eq_filter {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M)
    {p q : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) :
    ((List.finRange (q - p)).map (fun k ↦ f ⟨p + k.1, by omega⟩)).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p ≤ j.1 ∧ j.1 < q), f j := by
  rcases eq_or_lt_of_le hpq with rfl | hpq'
  · have hemp : Finset.univ.filter (fun j : Fin m ↦ p ≤ j.1 ∧ j.1 < p) = ∅ := by
      ext j; simp
    have hnil : List.finRange (p - p) = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, Nat.sub_self]
    rw [hemp, hnil]
    simp
  · rw [← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_nbij' (fun k : Fin (q - p) ↦ (⟨p + k.1, by omega⟩ : Fin m))
      (fun j : Fin m ↦ (⟨min (j.1 - p) (q - p - 1), by omega⟩ : Fin (q - p)))
      ?_ ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro k _
      ext; simp; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      ext; simp; omega
    · intro _ _
      rfl

private lemma isUnit_natCast_of_not_dvd_primePow {p r : ℕ} (hp : p.Prime)
    {q : ℕ} (hq : ¬ p ∣ q) : IsUnit (q : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcop : Nat.Coprime q (p ^ r) :=
    ((hp.coprime_iff_not_dvd.mpr hq).symm).pow_right r
  exact (ZMod.isUnit_iff_coprime q (p ^ r)).mpr hcop

end Helpers

/-! ### 3. Consecutive Unit-Weighted Zero-Sum Constant `C_{U(n)}(n)` -/

section Section3

/-- Unweighted consecutive zero-sum constant of `ℤ₂^a`: `C(ℤ₂^a) = 2^a`. -/
theorem weightedConsecZeroSum_pow_zmod_two (a : ℕ) :
    Module.weightedConsecZeroSum ℤ (Fin a → ZMod 2) {1} = 2 ^ a := by
  apply le_antisymm
  · exact (Module.weightedConsecZeroSum_le_card ℤ (Fin a → ZMod 2)
      (Set.singleton_nonempty 1)).trans_eq (by simp)
  · induction a with
    | zero =>
      rw [pow_zero]
      exact Module.one_le_weightedConsecZeroSum ℤ _ (Set.singleton_nonempty 1)
    | succ a ih =>
      rw [← Module.weightedConsecZeroSum_congr_addEquiv (finSuccAddEquiv a)]
      have h2 : Module.weightedConsecZeroSum ℤ (ZMod 2) {1} = 2 := by
        simpa using AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic (ZMod 2)
      calc
        2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ]
        _ ≤ Module.weightedConsecZeroSum ℤ (Fin a → ZMod 2) {1} *
              Module.weightedConsecZeroSum ℤ (ZMod 2) {1} :=
            Nat.mul_le_mul ih (by omega)
        _ ≤ Module.weightedConsecZeroSum ℤ ((Fin a → ZMod 2) × ZMod 2) {1} :=
            weightedConsecZeroSum_prod_same_ge_mul

/-- `ZMod 2`-module version of `C(ℤ₂^a) = 2^a`. -/
theorem weightedConsecZeroSum_zmod_pow_zmod_two (a : ℕ) :
    Module.weightedConsecZeroSum (ZMod 2) (Fin a → ZMod 2) {1} = 2 ^ a := by
  have heq :
      Module.weightedConsecZeroSum (ZMod 2) (Fin a → ZMod 2) {1} =
        Module.weightedConsecZeroSum ℤ (Fin a → ZMod 2) {1} := by
    simp only [Module.weightedConsecZeroSum_def, List.hasWeightedConsecZeroSum_iff,
      List.isWeightedZeroSum_singleton_one]
  exact heq.trans (weightedConsecZeroSum_pow_zmod_two a)

/-- Unweighted consecutive zero-sum constant of any finite abelian group `G`: `C(G) = |G|`. -/
theorem weightedConsecZeroSum_eq_card_of_addCommGroup (G : Type*) [AddCommGroup G] [Finite G] :
    Module.weightedConsecZeroSum ℤ G {1} = Nat.card G := by
  apply le_antisymm
  · exact Module.weightedConsecZeroSum_le_card ℤ G (Set.singleton_nonempty 1)
  · obtain ⟨iso⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
    have hchain := AddCommGroup.isInvariantFactorChain_invariantFactors G
    have : ∀ i : Fin (AddCommGroup.invariantFactors G).length,
        NeZero (AddCommGroup.invariantFactors G)[i] :=
      fun i ↦ ⟨(hchain.pos (List.getElem_mem i.2)).ne'⟩
    rw [Nat.card_congr iso.toEquiv, Module.weightedConsecZeroSum_congr_addEquiv iso]
    exact card_le_weightedConsecZeroSum_pi_fin _ fun i ↦
      (AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic
        (ZMod (AddCommGroup.invariantFactors G)[i])).ge

/-- Binary consecutive orthogonality lemma: given `v₁, ..., vₐ ∈ ℤ₂^m` with `m ≥ 2^a`, there
exists a non-zero vector `w ∈ ℤ₂^m` whose `1`-entries occupy consecutive positions and which
satisfies `w · vᵢ = 0` for every `i`. -/
theorem exists_consec_ones_dotProduct_eq_zero {a m : ℕ} (hm : 2 ^ a ≤ m)
    (v : Fin a → Fin m → ZMod 2) :
    ∃ w : Fin m → ZMod 2, w ≠ 0 ∧
      (∃ p q : ℕ, p < q ∧ q ≤ m ∧
        ∀ j : Fin m, w j = if p ≤ j.1 ∧ j.1 < q then 1 else 0) ∧
      ∀ i : Fin a, ∑ j : Fin m, w j * v i j = 0 := by
  let S : List (Fin a → ZMod 2) := List.ofFn (fun j : Fin m ↦ fun i : Fin a ↦ v i j)
  have hS_len : Module.weightedConsecZeroSum ℤ (Fin a → ZMod 2) {1} ≤ S.length := by
    rw [weightedConsecZeroSum_pow_zmod_two a, List.length_ofFn]
    exact hm
  obtain ⟨T, hTne, hTinf, hTwzs⟩ :=
    Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le (Set.singleton_nonempty 1) hS_len
  rw [List.isWeightedZeroSum_singleton_one] at hTwzs
  rcases hTinf with ⟨L, R, hLR⟩
  let p : ℕ := L.length
  let q : ℕ := L.length + T.length
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
  have hpq : p < q := by dsimp [p, q]; omega
  have hqm : q ≤ m := by
    have hlen := congrArg List.length hLR
    simp only [List.length_append, S, List.length_ofFn] at hlen
    dsimp [q]; omega
  have hT_eq : T = (S.drop p).take (q - p) := by
    have hsub : q - p = T.length := by dsimp [p, q]; omega
    rw [hsub, ← hLR, List.append_assoc, List.drop_left, List.take_left]
  let w : Fin m → ZMod 2 := fun j ↦ if p ≤ j.1 ∧ j.1 < q then 1 else 0
  refine ⟨w, ?_, ⟨p, q, hpq, hqm, fun _ ↦ rfl⟩, ?_⟩
  · intro hw0
    have h1 := congrFun hw0 ⟨p, by omega⟩
    simp [w, hpq] at h1
  · intro i
    have hsum_coord : T.sum i = 0 := by rw [hTwzs]; rfl
    rw [hT_eq, sum_ofFn_take_drop (fun j : Fin m ↦ fun k : Fin a ↦ v k j) hpq.le hqm,
      sum_map_finRange_eq_filter (fun j : Fin m ↦ fun k : Fin a ↦ v k j) hpq.le hqm,
      Finset.sum_apply] at hsum_coord
    rw [← hsum_coord, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w]

/-- Set-theoretic consecutive intersection parity lemma: given subsets `X₁, ..., Xₐ` of `Fin m`
with `m ≥ 2^a`, there exists a non-empty contiguous interval `Y ⊆ Fin m` such that `|Y ∩ Xᵢ|` is
even for every `i`. -/
theorem exists_consec_finset_even_inter {a m : ℕ} (hm : 2 ^ a ≤ m)
    (X : Fin a → Finset (Fin m)) :
    ∃ Y : Finset (Fin m), Y.Nonempty ∧
      (∃ p q : ℕ, p < q ∧ q ≤ m ∧
        Y = Finset.univ.filter fun j : Fin m ↦ p ≤ j.1 ∧ j.1 < q) ∧
      ∀ i : Fin a, Even (Y ∩ X i).card := by
  let v : Fin a → Fin m → ZMod 2 := fun i j ↦ if j ∈ X i then 1 else 0
  obtain ⟨w, _, ⟨p, q, hpq, hqm, hw⟩, hdot⟩ := exists_consec_ones_dotProduct_eq_zero hm v
  let Y : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ p ≤ j.1 ∧ j.1 < q
  refine ⟨Y, ⟨⟨p, by omega⟩, by simp [Y, hpq]⟩, ⟨p, q, hpq, hqm, rfl⟩, fun i ↦ ?_⟩
  have hcard : (((Y ∩ X i).card : ℕ) : ZMod 2) = 0 := by
    rw [← hdot i]
    have hfilter :
        ∑ j : Fin m, w j * v i j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ (p ≤ j.1 ∧ j.1 < q) ∧ j ∈ X i),
            (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hw j, v]
      split_ifs <;> simp_all
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext j
    simp [Y]
  have hdvd : 2 ∣ (Y ∩ X i).card := (ZMod.natCast_eq_zero_iff _ 2).mp hcard
  exact even_iff_two_dvd.mpr hdvd

/-- Chinese Remainder characterization of `U(n)`-weighted zero-sum sequences in `ZMod n`:
for `n ≠ 0`, `S` is `U(n)`-weighted zero-sum iff for every prime divisor `p` of `n`, its
reduction modulo `p ^ v_p(n)` is `U(p ^ v_p(n))`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_one_iff_primeFactors {n : ℕ} (hn : n ≠ 0)
    (S : List (ZMod n)) :
    S.IsWeightedZeroSum (ZMod.unitPowSet n 1) ↔
      ∀ p ∈ n.primeFactors,
        (S.map (ZMod.castHom (Nat.ordProj_dvd n p)
          (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
            (ZMod.unitPowSet (p ^ n.factorization p) 1) :=
  ZMod.isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors hn

private lemma not_dvd_pow_mono {p i j x : ℕ} (hij : i ≤ j) (h : ¬ p ^ i ∣ x) : ¬ p ^ j ∣ x :=
  fun hdvd ↦ h (dvd_trans (pow_dvd_pow p hij) hdvd)

private lemma exists_unit_mul_pow_of_layer {p r k : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ r)) (hdvd : p ^ k ∣ x.val) (hnot : ¬ p ^ (k + 1) ∣ x.val) :
    ∃ u : (ZMod (p ^ r))ˣ, x = (p : ZMod (p ^ r)) ^ k * (u : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let q : ℕ := x.val / p ^ k
  have hxq : p ^ k * q = x.val := Nat.mul_div_cancel' hdvd
  have hpq : ¬ p ∣ q := by
    intro hp_dvd
    apply hnot
    rw [← hxq, pow_succ]
    exact mul_dvd_mul_left (p ^ k) hp_dvd
  have hunit : IsUnit (q : ZMod (p ^ r)) := isUnit_natCast_of_not_dvd_primePow hp hpq
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← hxq]
  push_cast
  rfl

private lemma even_sum_pair_cancel {R : Type*} [CommRing R] {t : ℕ} (f : Fin (2 * t) → R)
    (hpair : ∀ q : Fin t, f ⟨2 * q.1, by omega⟩ + f ⟨2 * q.1 + 1, by omega⟩ = 0) :
    ∑ m : Fin (2 * t), f m = 0 := by
  induction t with
  | zero =>
    exact Fin.sum_univ_zero _
  | succ t ih =>
    have heq : 2 * (t + 1) = 2 * t + 2 := by omega
    refine (Fintype.sum_equiv (finCongr heq) _
      (fun m : Fin (2 * t + 2) ↦ f (m.cast heq.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have h1 := ih (fun m ↦ f ⟨m.1, by omega⟩) (fun q ↦ hpair ⟨q.1, by omega⟩)
    have hleft :
        ∑ i : Fin (2 * t), f ((Fin.castAdd 2 i).cast heq.symm) =
          ∑ m : Fin (2 * t), f ⟨m.1, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have h2 := hpair ⟨t, Nat.lt_succ_self t⟩
    rw [hleft, h1, zero_add]
    exact h2

private lemma sum_eq_zero_of_even_finset {R α : Type*} [CommRing R] [Finite α]
    {Y : Finset α} (hY : Even Y.card) (u : α → Rˣ)
    (g : α → R) (c : R) (hg : ∀ j ∈ Y, g j = c * (u j : R)) :
    ∃ a : Y → Rˣ, ∑ j : Y, (a j : R) * g j.1 = 0 := by
  classical
  have instF : Fintype α := Fintype.ofFinite α
  rcases hY with ⟨t, ht⟩
  have hcard : Fintype.card Y = 2 * t := by rw [Fintype.card_coe, ht, two_mul]
  let eqv : Y ≃ Fin (2 * t) := Fintype.equivFinOfCardEq hcard
  let a : Y → Rˣ := fun j ↦
    if hm : (eqv j).1 % 2 = 0 then
      u (eqv.symm ⟨(eqv j).1 + 1, by have := (eqv j).2; omega⟩)
    else
      -(u (eqv.symm ⟨(eqv j).1 - 1, by have := (eqv j).2; omega⟩))
  refine ⟨a, ?_⟩
  rw [← Equiv.sum_comp eqv.symm]
  have hpairs : ∀ q : Fin t,
      (a (eqv.symm ⟨2 * q.1, by omega⟩) : R) * g (eqv.symm ⟨2 * q.1, by omega⟩).1 +
      (a (eqv.symm ⟨2 * q.1 + 1, by omega⟩) : R) * g (eqv.symm ⟨2 * q.1 + 1, by omega⟩).1 = 0 := by
    intro q
    let j0 := eqv.symm ⟨2 * q.1, by omega⟩
    let j1 := eqv.symm ⟨2 * q.1 + 1, by omega⟩
    have hj0_eq : (eqv j0).1 = 2 * q.1 := by simp [j0]
    have hj1_eq : (eqv j1).1 = 2 * q.1 + 1 := by simp [j1]
    have ha0 : a j0 = u j1 := by
      dsimp [a]
      simp only [hj0_eq, Nat.mul_mod_right, ↓reduceDIte]
      rfl
    have ha1 : a j1 = -(u j0) := by
      dsimp [a]
      have hmod : (2 * q.1 + 1) % 2 ≠ 0 := by omega
      simp only [hj1_eq, hmod, ↓reduceDIte]
      have hsub : 2 * q.1 + 1 - 1 = 2 * q.1 := by omega
      simp only [hsub]
      rfl
    rw [ha0, ha1, hg j0.1 j0.2, hg j1.1 j1.2]
    push_cast
    ring
  exact even_sum_pair_cancel _ hpairs

private lemma pow_dvd_of_not_layer_nat {p x : ℕ} :
    ∀ m : ℕ, (∀ k < m, ¬ (p ^ k ∣ x ∧ ¬ p ^ (k + 1) ∣ x)) → p ^ m ∣ x
  | 0, _ => one_dvd x
  | m + 1, h => by
    have hm := pow_dvd_of_not_layer_nat m (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    by_contra hfail
    exact h m (Nat.lt_succ_self m) ⟨hm, hfail⟩

private noncomputable def primePowerIndexList (n : ℕ) :
    List (Σ p : n.primeFactors, Fin (n.factorization p)) :=
  (n.primeFactors.attach).toList.flatMap fun (p : n.primeFactors) ↦
    (List.finRange (n.factorization p.1)).map fun i ↦ (⟨p, i⟩ : Σ q : n.primeFactors,
      Fin (n.factorization q.1))

private lemma primePowerIndexList_nodup (n : ℕ) : (primePowerIndexList n).Nodup := by
  dsimp only [primePowerIndexList]
  rw [List.nodup_flatMap]
  refine ⟨fun p _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange _).map ?_
    intro i₁ i₂ h
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  · have hnd : n.primeFactors.attach.toList.Nodup := Finset.nodup_toList _
    rw [List.nodup_iff_pairwise_ne] at hnd
    refine hnd.imp fun hp x hx₁ hx₂ ↦ ?_
    simp only [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, heq⟩
    exact hp (congrArg Sigma.fst heq).symm

private lemma primePowerIndexList_mem {n : ℕ}
    (x : Σ p : n.primeFactors, Fin (n.factorization p.1)) :
    x ∈ primePowerIndexList n := by
  rcases x with ⟨p, i⟩
  dsimp only [primePowerIndexList]
  rw [List.mem_flatMap]
  refine ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), ?_⟩
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private lemma primePowerIndexList_length {n : ℕ} :
    (primePowerIndexList n).length = Ω n := by
  have hsum : (primePowerIndexList n).length = ∑ p ∈ n.primeFactors, n.factorization p := by
    dsimp only [primePowerIndexList]
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange]
    have h1 : (n.primeFactors.attach.toList.map fun p ↦ n.factorization p.1).sum =
        ∑ p ∈ n.primeFactors.attach, n.factorization p.1 := by
      rw [← Finset.sum_map_toList]
    rw [h1, Finset.sum_attach n.primeFactors (fun p ↦ n.factorization p)]
  rw [hsum, ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp [Finsupp.sum, Nat.support_factorization]

private lemma castHom_dvd_val_iff {n p r i : ℕ} [NeZero n] (hp_dvd : p ^ r ∣ n) (hir : i ≤ r)
    (s : ZMod n) : p ^ i ∣ (ZMod.castHom hp_dvd (ZMod (p ^ r)) s).val ↔ p ^ i ∣ s.val := by
  have hpi_dvd : p ^ i ∣ p ^ r := pow_dvd_pow p hir
  have hs_val : (ZMod.castHom hp_dvd (ZMod (p ^ r)) s).val = s.val % p ^ r := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast, ZMod.val_natCast]
  rw [hs_val, Nat.dvd_mod_iff hpi_dvd]

/-- Griffiths' prime-power lemma: for a prime `p`, `r ≥ 0`, and a sequence `S` in `ZMod (p^r)`,
if for each `i ∈ [1, r]` the set `{j : x_j ≢ 0 (mod p^i)}` has even cardinality, then `S` is
`U(p^r)`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow {p r : ℕ} (hp : p.Prime)
    (S : List (ZMod (p ^ r)))
    (heven : ∀ i ∈ Finset.Icc 1 r,
      Even (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val).card) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 1) := by
  classical
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let Y : ℕ → Finset (Fin S.length) := fun k ↦
    Finset.univ.filter fun j : Fin S.length ↦ p ^ k ∣ S[j].val ∧ ¬ p ^ (k + 1) ∣ S[j].val
  have hY_even : ∀ k ∈ Finset.range r, Even (Y k).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases k with _ | k
    · have hY0 : Y 0 = Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ 1 ∣ S[j].val := by
        ext j; simp [Y]
      rw [hY0]
      exact heven 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · let X₁ := Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ (k + 1) ∣ S[j].val
      let X₂ := Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ (k + 2) ∣ S[j].val
      have hsub : X₁ ⊆ X₂ := fun j hj ↦ by
        simp only [X₁, X₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact not_dvd_pow_mono (Nat.le_succ (k + 1)) hj
      have hsdiff : Y (k + 1) = X₂ \ X₁ := by
        ext j
        simp only [Y, X₁, X₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hcard_add : (Y (k + 1)).card + X₁.card = X₂.card := by
        rw [hsdiff]
        exact Finset.card_sdiff_add_card_eq_card hsub
      rcases heven (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨t₁, ht₁⟩
      rcases heven (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨t₂, ht₂⟩
      change X₁.card = t₁ + t₁ at ht₁
      change X₂.card = t₂ + t₂ at ht₂
      refine ⟨t₂ - t₁, ?_⟩
      omega
  have hY_disj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) Y := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Y k₁) (Y k₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hj₁.2 (dvd_trans (pow_dvd_pow p hlt) hj₂.1)
    · exact hne rfl
    · exact hj₂.2 (dvd_trans (pow_dvd_pow p hgt) hj₁.1)
  have hunit_ex : ∀ j : Fin S.length,
      ∃ u : (ZMod (p ^ r))ˣ,
        ∀ k < r, j ∈ Y k → S[j] = (p : ZMod (p ^ r)) ^ k * (u : ZMod (p ^ r)) := by
    intro j
    by_cases hex : ∃ k < r, j ∈ Y k
    · rcases hex with ⟨k, hkr, hjk⟩
      have hjk' := (Finset.mem_filter.mp hjk).2
      obtain ⟨u, hu⟩ := exists_unit_mul_pow_of_layer hp S[j] hjk'.1 hjk'.2
      refine ⟨u, fun k' hk' hjk'2 ↦ ?_⟩
      have hkeq : k' = k := by
        by_contra hne
        exact Finset.disjoint_left.mp (hY_disj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hkr)) hne) hjk'2 hjk
      subst hkeq
      exact hu
    · refine ⟨1, fun k hkr hjk ↦ (hex ⟨k, hkr, hjk⟩).elim⟩
  choose u hu using hunit_ex
  have hlayer_ex : ∀ k ∈ Finset.range r,
      ∃ a : (Y k) → (ZMod (p ^ r))ˣ,
        ∑ j : Y k, (a j : ZMod (p ^ r)) * S[j.1] = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact sum_eq_zero_of_even_finset (hY_even k (Finset.mem_range.mpr hk)) u
      (fun j ↦ S[j]) ((p : ZMod (p ^ r)) ^ k)
      fun j hj ↦ hu j k hk hj
  choose a_layer ha_layer using hlayer_ex
  let U := (Finset.range r).biUnion Y
  let wt_unit : Fin S.length → (ZMod (p ^ r))ˣ := fun j ↦
    if h : ∃ k ∈ Finset.range r, j ∈ Y k then
      a_layer h.choose h.choose_spec.1 ⟨j, h.choose_spec.2⟩
    else 1
  refine ⟨fun j ↦ (wt_unit j : ZMod (p ^ r)), fun j ↦ ⟨wt_unit j, pow_one _⟩, ?_⟩
  have hout : ∀ j : Fin S.length, j ∉ U → (wt_unit j : ZMod (p ^ r)) • S[j] = 0 := by
    intro j hjU
    have hnot : ∀ k < r, ¬ (p ^ k ∣ S[j].val ∧ ¬ p ^ (k + 1) ∣ S[j].val) := by
      intro k hk hYk
      exact hjU (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYk⟩⟩)
    have hpow_dvd : p ^ r ∣ S[j].val := pow_dvd_of_not_layer_nat r hnot
    have hSj0 : S[j] = 0 := by
      rw [← ZMod.natCast_zmod_val S[j], ZMod.natCast_eq_zero_iff]
      exact hpow_dvd
    simp [hSj0]
  rw [← Finset.sum_subset (Finset.subset_univ U) fun j _ hj ↦ hout j hj]
  rw [Finset.sum_biUnion hY_disj]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsub_sum : ∑ j ∈ Y k, (wt_unit j : ZMod (p ^ r)) • S[j] =
      ∑ j : Y k, (a_layer k hk j : ZMod (p ^ r)) * S[j.1] := by
    rw [← Finset.sum_coe_sort (Y k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hex : ∃ k' ∈ Finset.range r, j.1 ∈ Y k' := ⟨k, hk, j.2⟩
    have hkeq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hY_disj (Finset.mem_coe.mpr hex.choose_spec.1)
        (Finset.mem_coe.mpr hk) hne) hex.choose_spec.2 j.2
    have hwt : wt_unit j.1 = a_layer k hk j := by
      dsimp only [wt_unit]
      simp only [hex, ↓reduceDIte]
      have hcast_eq : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.range r) (hk₂ : k₂ ∈ Finset.range r)
          (hj₁ : j.1 ∈ Y k₁) (hj₂ : j.1 ∈ Y k₂), k₁ = k₂ →
          a_layer k₁ hk₁ ⟨j.1, hj₁⟩ = a_layer k₂ hk₂ ⟨j.1, hj₂⟩ := by
        rintro k₁ k₂ hk₁ hk₂ hj₁ hj₂ rfl
        rfl
      exact hcast_eq _ _ _ _ hkeq
    simp [hwt, smul_eq_mul]
  rw [hsub_sum, ha_layer k hk]

/-- Exact formula `C_{U(n)}(n) = 2^{Ω(n)}` for every positive integer `n`. -/
theorem weightedConsecZeroSum_unitPowSet_one {n : ℕ} (hn : n ≠ 0) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = 2 ^ (Ω n) := by
  have : NeZero n := ⟨hn⟩
  apply le_antisymm
  · rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 1)]
    refine ⟨pow_pos (by omega) _, fun S hS ↦ ?_⟩
    let idxList := primePowerIndexList n
    have hidx_len : idxList.length = Ω n := primePowerIndexList_length
    let eqvIdx : Fin (Ω n) ≃ Fin idxList.length := finCongr hidx_len.symm
    let X : Fin (Ω n) → Finset (Fin S.length) := fun t ↦
      let p := (idxList[eqvIdx t]).1.1
      let i := (idxList[eqvIdx t]).2.1 + 1
      Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val
    have hm : 2 ^ (Ω n) ≤ S.length := by omega
    obtain ⟨Y, hYne, ⟨a₀, b₀, hab, hbm, hYeq⟩, heven⟩ := exists_consec_finset_even_inter hm X
    let T := (S.drop a₀).take (b₀ - a₀)
    have hTne : T ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop]
      omega
    have hTinf : T <:+: S :=
      List.infix_iff_prefix_suffix.mpr ⟨S.drop a₀, List.take_prefix _ _, List.drop_suffix _ _⟩
    refine ⟨T, hTne, hTinf, ?_⟩
    rw [isWeightedZeroSum_unitPowSet_one_iff_primeFactors hn]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hproj_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have : NeZero (p ^ n.factorization p) :=
      ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    let f := ZMod.castHom hproj_dvd (ZMod (p ^ n.factorization p))
    refine isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow hp_prime (S := T.map f) ?_
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_lt : i - 1 < n.factorization p := by omega
    let x : Σ q : n.primeFactors, Fin (n.factorization q.1) := ⟨⟨p, hp⟩, ⟨i - 1, hi_lt⟩⟩
    have hx_mem : x ∈ idxList := primePowerIndexList_mem x
    obtain ⟨k_nat, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx_mem
    let t : Fin (Ω n) := eqvIdx.symm ⟨k_nat, hk_lt⟩
    have hXt : X t = Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val := by
      ext j
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx_eq : idxList[(eqvIdx t).1]'(eqvIdx t).2 = x := by
        simpa [t] using hxk
      have hp_eq : (idxList[(eqvIdx t).1]'(eqvIdx t).2).1.1 = p :=
        congrArg (fun z ↦ z.1.1) hidx_eq
      have hi_eq : (idxList[(eqvIdx t).1]'(eqvIdx t).2).2.1 + 1 = i := by
        have h := congrArg (fun z ↦ z.2.1) hidx_eq
        dsimp only [x] at h
        omega
      simp only [Fin.getElem_fin, hp_eq, hi_eq]
    have hTlen : T.length = b₀ - a₀ := by
      simp only [T, List.length_take, List.length_drop]
      omega
    have hTmap_len : (T.map f).length = b₀ - a₀ := by simp [hTlen]
    have hcast :
        (Finset.univ.filter fun j : Fin (T.map f).length ↦ ¬ p ^ i ∣ (T.map f)[j].val).card =
          (Y ∩ X t).card := by
      rw [hXt, hYeq]
      refine Finset.card_nbij'
        (fun j : Fin (T.map f).length ↦ (⟨a₀ + j.1, by omega⟩ : Fin S.length))
        (fun j : Fin S.length ↦
          (⟨min (j.1 - a₀) (b₀ - a₀ - 1), by omega⟩ : Fin (T.map f).length))
        ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        have hTf : (T.map f)[j] = f S[a₀ + j.1] := by
          simp [T, List.getElem_map, List.getElem_take, List.getElem_drop]
        rw [hTf] at hj
        exact fun h ↦ hj ((castHom_dvd_val_iff hproj_dvd hi.2 S[a₀ + j.1]).mpr h)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmin : min (j.1 - a₀) (b₀ - a₀ - 1) = j.1 - a₀ := by omega
        simp only [Fin.getElem_fin, hmin]
        have hTf : (T.map f)[j.1 - a₀] = f S[a₀ + (j.1 - a₀)] := by
          simp [T, List.getElem_map, List.getElem_take, List.getElem_drop]
        have hS_eq : S[a₀ + (j.1 - a₀)]'(by omega) = S[j.1] := by
          congr 1; omega
        rw [hTf, hS_eq]
        exact fun h ↦ hj.2 ((castHom_dvd_val_iff hproj_dvd hi.2 S[j.1]).mp h)
      · intro j _
        ext
        dsimp
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        ext
        dsimp
        omega
    rw [hcast]
    exact heven t
  · exact ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow n hn

end Section3

/-! ### 4. Unit-Weighted Davenport Constant `D_{U(n)}(n)` -/

section Section4

private lemma sub_list_of_support_of_sum_eq_zero {M : Type*} [AddCommMonoid M]
    (S : List M) (c : Fin S.length → ZMod 2)
    (hsum : ∑ i : Fin S.length, (if c i = 1 then S[i] else 0) = 0)
    (hsupp : ∃ i, c i = 1) :
    ∃ T : List M, T ≠ [] ∧ T <+ S ∧ T.sum = 0 := by
  have aux : ∀ (L : List M) (d : Fin L.length → ZMod 2),
      ∃ T : List M, T <+ L ∧ T.length = (Finset.univ.filter fun i ↦ d i = 1).card ∧
        T.sum = ∑ i : Fin L.length, if d i = 1 then L[i] else 0 := by
    intro L
    induction L with
    | nil =>
      intro d
      exact ⟨[], List.Sublist.refl [], by simp, by simp⟩
    | cons x xs ih =>
      intro d
      obtain ⟨T, hTsub, hTlen, hTsum⟩ := ih (fun i ↦ d i.succ)
      by_cases hd0 : d 0 = 1
      · refine ⟨x :: T, List.Sublist.cons_cons x hTsub, ?_, ?_⟩
        · rw [Finset.card_filter]
          change T.length + 1 = ∑ i : Fin (xs.length + 1), if d i = 1 then 1 else 0
          rw [Fin.sum_univ_succ]
          simp [hd0, hTlen, add_comm]
        · change x + T.sum = ∑ i : Fin (xs.length + 1), if d i = 1 then (x :: xs)[i] else 0
          rw [Fin.sum_univ_succ]
          simp [hd0, hTsum]
      · refine ⟨T, List.Sublist.cons x hTsub, ?_, ?_⟩
        · rw [Finset.card_filter]
          change T.length = ∑ i : Fin (xs.length + 1), if d i = 1 then 1 else 0
          rw [Fin.sum_univ_succ]
          simp [hd0, hTlen]
        · change T.sum = ∑ i : Fin (xs.length + 1), if d i = 1 then (x :: xs)[i] else 0
          rw [Fin.sum_univ_succ]
          simp [hd0, hTsum]
  obtain ⟨T, hTsub, hTlen, hTsum⟩ := aux S c
  rcases hsupp with ⟨i₀, hi₀⟩
  have hpos : 0 < T.length := by
    rw [hTlen]
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨T, List.length_pos_iff.mp hpos, hTsub, hTsum.trans hsum⟩

private lemma basis_list_no_zero_sum_subseq {a : ℕ} :
    ∀ {T : List (Fin a → ZMod 2)},
      T ≠ [] → T <+ List.ofFn (fun i j : Fin a ↦ if i = j then (1 : ZMod 2) else 0) →
      T.sum ≠ 0 := by
  have gen : ∀ (n : ℕ) (L : List (Fin n)) (_ : L.Nodup) (T : List (Fin a → ZMod 2)),
      ∀ (f : Fin n → Fin a), Function.Injective f →
      T <+ L.map (fun i j ↦ if f i = j then (1 : ZMod 2) else 0) →
      T ≠ [] → T.sum ≠ 0 := by
    intro n L hnd
    induction L with
    | nil =>
      intro T _ _ hsub hne
      exact (hne (List.sublist_nil.mp hsub)).elim
    | cons x xs ih =>
      intro T f hf hsub hne
      rw [List.nodup_cons] at hnd
      rw [List.map_cons] at hsub
      cases hsub with
      | cons _ hdrop =>
        exact ih hnd.2 T f hf hdrop hne
      | cons_cons _ hkeep =>
        rename_i T'
        intro hsum
        have hfx_zero : ((fun j : Fin a ↦ if f x = j then (1 : ZMod 2) else 0) :: T').sum (f x) =
            0 := by
          rw [hsum]; rfl
        rw [List.sum_cons, Pi.add_apply] at hfx_zero
        have htail_zero : ∀ y ∈ xs.map (fun i j ↦ if f i = j then (1 : ZMod 2) else 0),
            y (f x) = 0 := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have hzx : z ≠ x := fun h ↦ hnd.1 (h ▸ hz)
          simp [hf.ne hzx]
        have hT'_zero : ∀ v ∈ T', v (f x) = 0 := fun v hv ↦
          htail_zero v (hkeep.subset hv)
        have hT'_sum : T'.sum (f x) = 0 := by
          clear hfx_zero hsum hkeep hne hnd htail_zero
          induction T' with
          | nil => rfl
          | cons hd tl iht =>
            rw [List.sum_cons, Pi.add_apply, hT'_zero hd (List.mem_cons_self ..),
              iht fun v hv ↦ hT'_zero v (List.mem_cons_of_mem _ hv), zero_add]
        simp [hT'_sum] at hfx_zero
  intro T hne hsub
  have hof : List.ofFn (fun i j : Fin a ↦ if i = j then (1 : ZMod 2) else 0) =
      (List.finRange a).map (fun i j ↦ if i = j then (1 : ZMod 2) else 0) := by
    rw [List.ofFn_eq_map]
  rw [hof] at hsub
  exact gen a (List.finRange a) (List.nodup_finRange a) T id Function.injective_id hsub hne

/-- Unweighted Davenport constant of `ℤ₂^a`: `D(ℤ₂^a) = a + 1`. -/
theorem weightedDavenport_pow_zmod_two (a : ℕ) :
    Module.weightedDavenport ℤ (Fin a → ZMod 2) {1} = a + 1 := by
  have h1 : ({1} : Set ℤ).Nonempty := Set.singleton_nonempty 1
  rw [Module.weightedDavenport_eq_iff h1]
  refine ⟨Nat.succ_pos a, ?_, ?_⟩
  · intro S hS
    have hfin : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := Module.finrank_fin_fun (ZMod 2)
    have hlin : ¬ LinearIndependent (ZMod 2) (fun i : Fin S.length ↦ S[i]) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [hfin, Fintype.card_fin, hS] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, i₀, hi₀⟩
    have hc_one : ∀ i, c i = 0 ∨ c i = 1 := fun i ↦
      match c i with
      | 0 => Or.inl rfl
      | 1 => Or.inr rfl
    have hi₀_one : c i₀ = 1 := (hc_one i₀).resolve_left hi₀
    have hsum_ite : ∑ i : Fin S.length, (if c i = 1 then S[i] else 0) = 0 := by
      trans ∑ i : Fin S.length, c i • S[i]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hc_one i with h0 | h1'
        · simp [h0]
        · simp [h1']
      · exact hsum
    obtain ⟨T, hTne, hTsub, hTsum⟩ :=
      sub_list_of_support_of_sum_eq_zero S c hsum_ite ⟨i₀, hi₀_one⟩
    exact ⟨T, hTne, hTsub, (List.isWeightedZeroSum_singleton_one).mpr hTsum⟩
  · let e : Fin a → (Fin a → ZMod 2) := fun i j ↦ if i = j then 1 else 0
    refine ⟨List.ofFn e, List.length_ofFn, ?_⟩
    rintro ⟨T, hTne, hTsub, hTwzs⟩
    rw [List.isWeightedZeroSum_singleton_one] at hTwzs
    exact basis_list_no_zero_sum_subseq hTne hTsub hTwzs

/-- `ZMod 2`-module version of `D(ℤ₂^a) = a + 1`. -/
theorem weightedDavenport_zmod_pow_zmod_two (a : ℕ) :
    Module.weightedDavenport (ZMod 2) (Fin a → ZMod 2) {1} = a + 1 := by
  have heq :
      Module.weightedDavenport (ZMod 2) (Fin a → ZMod 2) {1} =
        Module.weightedDavenport ℤ (Fin a → ZMod 2) {1} := by
    simp only [Module.weightedDavenport_def, List.hasWeightedZeroSumSubseq_iff,
      List.isWeightedZeroSum_singleton_one]
  exact heq.trans (weightedDavenport_pow_zmod_two a)

/-- Binary orthogonality lemma: given `v₁, ..., vₐ ∈ ℤ₂^m` with `m ≥ a + 1`, there exists a
non-zero vector `w ∈ ℤ₂^m` with `w · vᵢ = 0` for every `i`. -/
theorem exists_ne_zero_dotProduct_eq_zero {a m : ℕ} (hm : a + 1 ≤ m)
    (v : Fin a → Fin m → ZMod 2) :
    ∃ w : Fin m → ZMod 2, w ≠ 0 ∧ ∀ i : Fin a, ∑ j : Fin m, w j * v i j = 0 := by
  let S : List (Fin a → ZMod 2) := List.ofFn (fun j : Fin m ↦ fun i : Fin a ↦ v i j)
  have hS_len : Module.weightedDavenport ℤ (Fin a → ZMod 2) {1} ≤ S.length := by
    rw [weightedDavenport_pow_zmod_two a, List.length_ofFn]
    exact hm
  obtain ⟨T, hTne, hTsub, hTwzs⟩ :=
    Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le (Set.singleton_nonempty 1) hS_len
  rw [List.isWeightedZeroSum_singleton_one] at hTwzs
  have hsub_idx : ∀ {K : List (Fin m)} {L : List (Fin a → ZMod 2)},
      L <+ K.map (fun j : Fin m ↦ fun i : Fin a ↦ v i j) →
      ∃ J : List (Fin m), J <+ K ∧ J.map (fun j i ↦ v i j) = L := by
    intro K
    induction K with
    | nil =>
      intro L hL
      obtain rfl := List.sublist_nil.mp hL
      exact ⟨[], List.Sublist.refl [], rfl⟩
    | cons x xs ih =>
      intro L hL
      rw [List.map_cons] at hL
      cases hL with
      | cons _ hdrop =>
        obtain ⟨J, hJK, hmap⟩ := ih hdrop
        exact ⟨J, List.Sublist.cons x hJK, hmap⟩
      | cons_cons _ hkeep =>
        obtain ⟨J, hJK, hmap⟩ := ih hkeep
        exact ⟨x :: J, List.Sublist.cons_cons x hJK, by simp [hmap]⟩
  have hS_map : S = (List.finRange m).map (fun j : Fin m ↦ fun i : Fin a ↦ v i j) := by
    simp [S, List.ofFn_eq_map]
  obtain ⟨J, hJsub, hJmap⟩ := hsub_idx (hS_map ▸ hTsub)
  have hJne : J ≠ [] := fun h ↦ hTne (by rw [← hJmap, h, List.map_nil])
  have hJnd : J.Nodup := hJsub.nodup (List.nodup_finRange m)
  let Y : Finset (Fin m) := J.toFinset
  have hYne : Y.Nonempty := by
    rcases List.exists_mem_of_ne_nil J hJne with ⟨j₀, hj₀⟩
    exact ⟨j₀, List.mem_toFinset.mpr hj₀⟩
  let w : Fin m → ZMod 2 := fun j ↦ if j ∈ Y then 1 else 0
  refine ⟨w, ?_, fun i ↦ ?_⟩
  · intro hw0
    rcases hYne with ⟨j₀, hj₀⟩
    have h1 := congrFun hw0 j₀
    simp [w, hj₀] at h1
  · have hsum_coord : T.sum i = 0 := by rw [hTwzs]; rfl
    have hT_map_sum : T.sum i = ∑ j ∈ Y, v i j := by
      rw [← hJmap]
      have aux_sum : ∀ (K : List (Fin m)), K.Nodup →
          ((K.map (fun j : Fin m ↦ fun i : Fin a ↦ v i j)).sum) i =
            ∑ j ∈ K.toFinset, v i j := by
        intro K hK
        induction K with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hK
          rw [List.map_cons, List.sum_cons, Pi.add_apply, List.toFinset_cons,
            Finset.sum_insert (List.mem_toFinset.not.mpr hK.1), ih hK.2]
      exact aux_sum J hJnd
    rw [← hT_map_sum.symm.trans hsum_coord]
    have hfilter : ∑ j : Fin m, w j * v i j = ∑ j ∈ Y, v i j := by
      trans ∑ j : Fin m, if j ∈ Y then v i j else 0
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [w]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hfilter

/-- Set-theoretic intersection parity lemma: given subsets `X₁, ..., Xₐ` of `Fin m` with
`m ≥ a + 1`, there exists a non-empty subset `Y ⊆ Fin m` such that `|Y ∩ Xᵢ|` is even for
every `i`. -/
theorem exists_nonempty_finset_even_inter {a m : ℕ} (hm : a + 1 ≤ m)
    (X : Fin a → Finset (Fin m)) :
    ∃ Y : Finset (Fin m), Y.Nonempty ∧ ∀ i : Fin a, Even (Y ∩ X i).card := by
  let v : Fin a → Fin m → ZMod 2 := fun i j ↦ if j ∈ X i then 1 else 0
  obtain ⟨w, hwne, hdot⟩ := exists_ne_zero_dotProduct_eq_zero hm v
  let Y : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ w j = 1
  have hYne : Y.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    apply hwne
    ext j
    have hj_not : w j ≠ 1 := by
      intro hj1
      have : j ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
      rw [hnone] at this
      exact Finset.notMem_empty j this
    have h01 : w j = 0 ∨ w j = 1 :=
      match w j with
      | 0 => Or.inl rfl
      | 1 => Or.inr rfl
    exact h01.resolve_right hj_not
  refine ⟨Y, hYne, fun i ↦ ?_⟩
  have hcard : (((Y ∩ X i).card : ℕ) : ZMod 2) = 0 := by
    rw [← hdot i]
    have hfilter :
        ∑ j : Fin m, w j * v i j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ w j = 1 ∧ j ∈ X i), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwj : w j = 0 ∨ w j = 1 :=
        match w j with
        | 0 => Or.inl rfl
        | 1 => Or.inr rfl
      rcases hwj with h | h <;> simp only [h, v] <;> split_ifs <;> simp_all
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext j
    simp [Y]
  have hdvd : 2 ∣ (Y ∩ X i).card := (ZMod.natCast_eq_zero_iff _ 2).mp hcard
  exact even_iff_two_dvd.mpr hdvd

private lemma not_hasWeightedZeroSumSubseq_primeFactors_witness {n : ℕ} (hn : n ≠ 0) :
    let f : (p : n.primeFactors) → Fin (n.factorization p.1) → ZMod n :=
      fun p j ↦ ((n / p.1 ^ (j.1 + 1) : ℕ) : ZMod n)
    let S : List (ZMod n) := (primePowerIndexList n).map fun x ↦ f x.1 x.2
    S.length = Ω n ∧ ¬ S.HasWeightedZeroSumSubseq (ZMod.unitPowSet n 1) := by
  classical
  have : NeZero n := ⟨hn⟩
  let f : (p : n.primeFactors) → Fin (n.factorization p.1) → ZMod n :=
    fun p j ↦ ((n / p.1 ^ (j.1 + 1) : ℕ) : ZMod n)
  let S : List (ZMod n) := (primePowerIndexList n).map fun x ↦ f x.1 x.2
  have hlen : S.length = Ω n := by
    rw [List.length_map, primePowerIndexList_length]
  refine ⟨hlen, ?_⟩
  rintro ⟨T, hTne, hTsub, w, hw, hsum⟩
  have hsub_idx : ∀ {K : List (Σ p : n.primeFactors, Fin (n.factorization p.1))}
      {L : List (ZMod n)}, L <+ K.map (fun x ↦ f x.1 x.2) →
      ∃ J : List (Σ p : n.primeFactors, Fin (n.factorization p.1)),
        J <+ K ∧ J.map (fun x ↦ f x.1 x.2) = L := by
    intro K
    induction K with
    | nil =>
      intro L hL
      obtain rfl := List.sublist_nil.mp hL
      exact ⟨[], List.Sublist.refl [], rfl⟩
    | cons x xs ih =>
      intro L hL
      rw [List.map_cons] at hL
      cases hL with
      | cons _ hdrop =>
        obtain ⟨J, hJK, hmap⟩ := ih hdrop
        exact ⟨J, List.Sublist.cons x hJK, hmap⟩
      | cons_cons _ hkeep =>
        obtain ⟨J, hJK, hmap⟩ := ih hkeep
        exact ⟨x :: J, List.Sublist.cons_cons x hJK, by simp [hmap]⟩
  obtain ⟨J, hJsub, hJmap⟩ := hsub_idx hTsub
  have hJne : J ≠ [] := fun h ↦ hTne (by rw [← hJmap, h, List.map_nil])
  have hJnd : J.Nodup := hJsub.nodup (primePowerIndexList_nodup n)
  rcases List.exists_mem_of_ne_nil J hJne with ⟨x₀, hx₀⟩
  let p := x₀.1.1
  have hp_mem : p ∈ n.primeFactors := x₀.1.2
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  let Jp := J.filter fun x ↦ x.1.1 = p
  have hJp_ne : Jp ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx₀, by simp [p]⟩)
  let maxIdx : Fin (n.factorization p) := by
    let S_p : Finset ℕ := (Jp.map fun x ↦ x.2.1).toFinset
    have hSp_ne : S_p.Nonempty := by
      rcases List.exists_mem_of_ne_nil Jp hJp_ne with ⟨x, hx⟩
      exact ⟨x.2.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    let m := S_p.max' hSp_ne
    have hm_mem : m ∈ S_p := Finset.max'_mem S_p hSp_ne
    have hm_ex : ∃ x ∈ Jp, x.2.1 = m := by
      simpa [S_p] using List.mem_toFinset.mp hm_mem
    let x_m := hm_ex.choose
    have hx_m_eq : x_m.1.1 = p :=
      of_decide_eq_true (List.mem_filter.mp hm_ex.choose_spec.1).2
    exact ⟨m, by rw [← hm_ex.choose_spec.2, ← hx_m_eq]; exact x_m.2.2⟩
  let m := maxIdx.1
  have hm_lt : m < n.factorization p := maxIdx.2
  have hm_mem_J :
      (⟨⟨p, hp_mem⟩, maxIdx⟩ : Σ q : n.primeFactors, Fin (n.factorization q.1)) ∈ J := by
    let S_p : Finset ℕ := (Jp.map fun x ↦ x.2.1).toFinset
    have hSp_ne : S_p.Nonempty := by
      rcases List.exists_mem_of_ne_nil Jp hJp_ne with ⟨x, hx⟩
      exact ⟨x.2.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    have hm_mem : S_p.max' hSp_ne ∈ S_p := Finset.max'_mem S_p hSp_ne
    have hm_ex : ∃ x ∈ Jp, x.2.1 = S_p.max' hSp_ne := by
      simpa [S_p] using List.mem_toFinset.mp hm_mem
    rcases hm_ex with ⟨x, hxJp, hxm⟩
    rcases List.mem_filter.mp hxJp with ⟨hxJ, hxp⟩
    have hxp' : x.1.1 = p := of_decide_eq_true hxp
    have hx_eq : x = ⟨⟨p, hp_mem⟩, maxIdx⟩ := by
      rcases x with ⟨⟨q, hq⟩, ⟨j, hj⟩⟩
      dsimp only at hxp' hxm
      subst hxp'
      congr 1
      ext
      exact hxm
    exact hx_eq ▸ hxJ
  have hm_max : ∀ x ∈ J, x.1.1 = p → x.2.1 ≤ m := by
    intro x hxJ hxp
    have hxJp : x ∈ Jp := List.mem_filter.mpr ⟨hxJ, decide_eq_true hxp⟩
    have hmem : x.2.1 ∈ (Jp.map fun z ↦ z.2.1).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hxJp, rfl⟩)
    exact Finset.le_max' _ _ hmem
  let mod_pow := p ^ (n.factorization p - m)
  have hproj_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have hmod_dvd : mod_pow ∣ n := by
    dsimp [mod_pow]
    exact dvd_trans (pow_dvd_pow p (Nat.sub_le _ _)) hproj_dvd
  have hproj_eq : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
    (Nat.mul_div_cancel' hproj_dvd).symm
  have hcop_rem : ¬ p ∣ (n / p ^ (n.factorization p)) := by
    intro hdvd
    have hpow1 : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [hproj_eq]
      exact mul_dvd_mul_left _ hdvd
    exact Nat.pow_succ_factorization_not_dvd hn hp_prime hpow1
  let phi := ZMod.castHom hmod_dvd (ZMod mod_pow)
  have hphi_sum : ∑ i : Fin T.length, phi (w i) * phi T[i] = 0 := by
    have h := congrArg phi hsum
    rw [map_zero, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [smul_eq_mul, map_mul]
  have hJ_len : J.length = T.length := by rw [← hJmap, List.length_map]
  have hphi_J : ∑ i : Fin J.length,
      phi (w (i.cast hJ_len)) * phi (f J[i].1 J[i].2) = 0 := by
    refine (Fintype.sum_equiv (finCongr hJ_len) _ _ fun i ↦ ?_).trans hphi_sum
    have hTi : T[i.1]'(hJ_len ▸ i.2) = f J[i].1 J[i].2 := by
      have h1 : (J.map fun x ↦ f x.1 x.2)[i.1] = f J[i].1 J[i].2 := List.getElem_map _
      rw [← h1]
      congr 1
      exact hJmap.symm
    simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast]
    rw [hTi]
    rfl
  have hother_zero : ∀ i : Fin J.length,
      (J[i].1.1 ≠ p ∨ (J[i].1.1 = p ∧ J[i].2.1 < m)) → phi (f J[i].1 J[i].2) = 0 := by
    intro i hcase
    dsimp only [f, phi]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    rcases hcase with hne | ⟨hxp, hlt⟩
    · have hq_dvd : J[i].1.1 ^ (J[i].2.1 + 1) ∣ n :=
        dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt J[i].2.2)) (Nat.ordProj_dvd n _)
      have hcop : Nat.Coprime (p ^ n.factorization p) (J[i].1.1 ^ (J[i].2.1 + 1)) :=
        (hp_prime.coprime_iff_not_dvd.mpr fun h ↦
          hne ((Nat.prime_dvd_prime_iff_eq hp_prime
            (Nat.prime_of_mem_primeFactors J[i].1.2)).mp h).symm).pow _ _
      have hdiv_n : J[i].1.1 ^ (J[i].2.1 + 1) * (n / J[i].1.1 ^ (J[i].2.1 + 1)) = n :=
        Nat.mul_div_cancel' hq_dvd
      have hpow_q_dvd : p ^ (n.factorization p) ∣ n / J[i].1.1 ^ (J[i].2.1 + 1) :=
        hcop.dvd_of_dvd_mul_left (hdiv_n.symm ▸ hproj_dvd)
      exact dvd_trans (pow_dvd_pow p (Nat.sub_le _ _)) hpow_q_dvd
    · have hpow_eq : J[i].1.1 ^ (J[i].2.1 + 1) = p ^ (J[i].2.1 + 1) :=
        congrArg (· ^ (J[i].2.1 + 1)) hxp
      rw [hpow_eq]
      have hj_le : J[i].2.1 + 1 ≤ m := hlt
      have hdiv_eq : p ^ (n.factorization p - (J[i].2.1 + 1)) *
          (n / p ^ (n.factorization p)) = n / p ^ (J[i].2.1 + 1) := by
        apply Nat.eq_div_of_mul_eq_left (pow_ne_zero _ hp_prime.ne_zero)
        calc
          p ^ (n.factorization p - (J[i].2.1 + 1)) * (n / p ^ (n.factorization p)) *
              p ^ (J[i].2.1 + 1)
              = (p ^ (n.factorization p - (J[i].2.1 + 1)) * p ^ (J[i].2.1 + 1)) *
                  (n / p ^ (n.factorization p)) := by ring
          _ = p ^ n.factorization p * (n / p ^ (n.factorization p)) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ = n := hproj_eq.symm
      rw [← hdiv_eq]
      refine dvd_mul_of_dvd_left (pow_dvd_pow p ?_) _
      simp only [Fin.getElem_fin] at hj_le ⊢
      omega
  obtain ⟨i_m, hi_m_lt, hi_m_eq⟩ := List.mem_iff_getElem.mp hm_mem_J
  let i_fin : Fin J.length := ⟨i_m, hi_m_lt⟩
  have hsingle : ∀ i : Fin J.length, i ≠ i_fin → phi (f J[i].1 J[i].2) = 0 := by
    intro i hne
    apply hother_zero i
    by_cases hxp : J[i].1.1 = p
    · right
      refine ⟨hxp, ?_⟩
      have hle : J[i].2.1 ≤ m := hm_max J[i] (List.getElem_mem _) hxp
      have hne_val : J[i] ≠ J[i_fin] := fun heq ↦
        hne (Fin.ext (hJnd.getElem_inj_iff.mp heq))
      have hne_m : J[i].2.1 ≠ m := by
        intro hjm
        apply hne_val
        have hJi_eq : J[i] = ⟨⟨p, hp_mem⟩, maxIdx⟩ := by
          rcases h : J[i] with ⟨⟨q, hq⟩, ⟨j, hj⟩⟩
          have hq1 : q = p := by rw [h] at hxp; exact hxp
          have hj1 : j = m := by rw [h] at hjm; exact hjm
          subst hq1
          congr 1
          ext
          exact hj1
        exact hJi_eq.trans hi_m_eq.symm
      omega
    · exact Or.inl hxp
  have hsum_single : ∑ i : Fin J.length,
      phi (w (i.cast hJ_len)) * phi (f J[i].1 J[i].2) =
      phi (w (i_fin.cast hJ_len)) * phi (f J[i_fin].1 J[i_fin].2) := by
    rw [Finset.sum_eq_single i_fin]
    · intro i _ hne
      rw [hsingle i hne, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum_single] at hphi_J
  have hJm_eq : f J[i_fin].1 J[i_fin].2 = f ⟨p, hp_mem⟩ maxIdx := by
    change f J[i_m].1 J[i_m].2 = f ⟨p, hp_mem⟩ maxIdx
    rw [hi_m_eq]
  rw [hJm_eq] at hphi_J
  have hw_unit : IsUnit (phi (w (i_fin.cast hJ_len))) := by
    have hw_mem := hw (i_fin.cast hJ_len)
    rw [ZMod.mem_unitPowSet_iff] at hw_mem
    rcases hw_mem with ⟨u, hu⟩
    rw [pow_one] at hu
    rw [← hu]
    exact (Units.map phi.toMonoidHom u).isUnit
  have hzero_m : phi (f ⟨p, hp_mem⟩ maxIdx) = 0 := hw_unit.mul_right_eq_zero.mp hphi_J
  dsimp only [f, phi] at hzero_m
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hzero_m
  have hdiv_m : p ^ (n.factorization p - (m + 1)) * (n / p ^ (n.factorization p)) =
      n / p ^ (m + 1) := by
    apply Nat.eq_div_of_mul_eq_left (pow_ne_zero _ hp_prime.ne_zero)
    calc
      p ^ (n.factorization p - (m + 1)) * (n / p ^ (n.factorization p)) * p ^ (m + 1)
          = (p ^ (n.factorization p - (m + 1)) * p ^ (m + 1)) *
              (n / p ^ (n.factorization p)) := by ring
      _ = p ^ n.factorization p * (n / p ^ (n.factorization p)) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = n := hproj_eq.symm
  rw [← hdiv_m] at hzero_m
  have hmod_cop : Nat.Coprime mod_pow (n / p ^ (n.factorization p)) :=
    (hp_prime.coprime_iff_not_dvd.mpr hcop_rem).pow_left _
  have hpow_dvd_pow := hmod_cop.dvd_of_dvd_mul_right hzero_m
  have hle_exp := (Nat.pow_dvd_pow_iff_le_right hp_prime.one_lt).mp hpow_dvd_pow
  omega

private lemma card_filter_fin_eq_countP {α : Type*} (P : α → Prop) [DecidablePred P] (L : List α) :
    (Finset.univ.filter fun u : Fin L.length ↦ P L[u]).card = L.countP (fun x ↦ decide (P x)) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, Finset.card_filter]
    change ∑ u : Fin (tl.length + 1), (if P (a :: tl)[u] then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if P a then 1 else 0) + ∑ u : Fin tl.length, (if P tl[u] then 1 else 0) = _
    rw [← Finset.card_filter, ih]
    by_cases ha : P a <;> simp [ha, add_comm]

/-- Exact formula `D_{U(n)}(n) = Ω(n) + 1` for every positive integer `n`. -/
theorem weightedDavenport_unitPowSet_one {n : ℕ} (hn : n ≠ 0) :
    Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = Ω n + 1 := by
  have : NeZero n := ⟨hn⟩
  apply le_antisymm
  · rw [Module.weightedDavenport_le_iff (ZMod.unitPowSet_nonempty n 1)]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    let idxList := primePowerIndexList n
    have hidx_len : idxList.length = Ω n := primePowerIndexList_length
    let eqvIdx : Fin (Ω n) ≃ Fin idxList.length := finCongr hidx_len.symm
    let X : Fin (Ω n) → Finset (Fin S.length) := fun t ↦
      let p := (idxList[eqvIdx t]).1.1
      let i := (idxList[eqvIdx t]).2.1 + 1
      Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val
    have hm : Ω n + 1 ≤ S.length := by omega
    obtain ⟨Y, hYne, heven⟩ := exists_nonempty_finset_even_inter hm X
    let T : List (ZMod n) := (List.finRange S.length).filterMap fun j ↦
      if j ∈ Y then some S[j] else none
    have hTne : T ≠ [] := by
      rcases hYne with ⟨j₀, hj₀⟩
      exact List.ne_nil_of_mem (a := S[j₀])
        (List.mem_filterMap.mpr ⟨j₀, List.mem_finRange j₀, by simp [hj₀]⟩)
    have hTsub : T <+ S := by
      have aux_sub : ∀ (K : List (Fin S.length)),
          (K.filterMap fun j ↦ if j ∈ Y then some S[j] else none) <+ K.map (fun j ↦ S[j]) := by
        intro K
        induction K with
        | nil => simp
        | cons j js ih =>
          rw [List.filterMap_cons, List.map_cons]
          split_ifs
          · exact List.Sublist.cons_cons _ ih
          · exact List.Sublist.cons _ ih
      have hS_fin : (List.finRange S.length).map (fun j ↦ S[j]) = S := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp
      exact hS_fin ▸ aux_sub _
    refine ⟨T, hTne, hTsub, ?_⟩
    rw [isWeightedZeroSum_unitPowSet_one_iff_primeFactors hn]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hproj_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    let f := ZMod.castHom hproj_dvd (ZMod (p ^ n.factorization p))
    refine isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow hp_prime (S := T.map f) ?_
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_lt : i - 1 < n.factorization p := by omega
    let x : Σ q : n.primeFactors, Fin (n.factorization q.1) := ⟨⟨p, hp⟩, ⟨i - 1, hi_lt⟩⟩
    have hx_mem : x ∈ idxList := primePowerIndexList_mem x
    obtain ⟨k_nat, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx_mem
    let t : Fin (Ω n) := eqvIdx.symm ⟨k_nat, hk_lt⟩
    have hXt : X t = Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val := by
      ext j
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx_eq : idxList[(eqvIdx t).1]'(eqvIdx t).2 = x := by
        simpa [t] using hxk
      have hp_eq : (idxList[(eqvIdx t).1]'(eqvIdx t).2).1.1 = p :=
        congrArg (fun z ↦ z.1.1) hidx_eq
      have hi_eq : (idxList[(eqvIdx t).1]'(eqvIdx t).2).2.1 + 1 = i := by
        have h := congrArg (fun z ↦ z.2.1) hidx_eq
        dsimp only [x] at h
        omega
      simp only [Fin.getElem_fin, hp_eq, hi_eq]
    have hcount_eq : ∀ (K : List (Fin S.length)), K.Nodup →
        (K.filterMap fun j ↦ if j ∈ Y then some (f S[j]) else none).countP
          (fun z ↦ decide (¬ p ^ i ∣ z.val)) =
        (K.toFinset ∩ (Y ∩ X t)).card := by
      intro K hK
      induction K with
      | nil => simp
      | cons j js ih =>
        rw [List.nodup_cons] at hK
        rw [List.filterMap_cons]
        by_cases hjY : j ∈ Y
        · simp only [hjY, ↓reduceIte, List.countP_cons, List.toFinset_cons]
          by_cases hjX : j ∈ X t
          · have hnot : ¬ p ^ i ∣ (f S[j]).val := by
              rw [castHom_dvd_val_iff hproj_dvd hi.2]
              rw [hXt, Finset.mem_filter] at hjX
              exact hjX.2
            have hmem : j ∈ Y ∩ X t := Finset.mem_inter.mpr ⟨hjY, hjX⟩
            have hnotin : j ∉ js.toFinset ∩ (Y ∩ X t) := fun h ↦
              hK.1 (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
            rw [decide_eq_true hnot, ih hK.2, Finset.insert_inter_of_mem hmem,
              Finset.card_insert_of_notMem hnotin]
            simp
          · have hdvd : p ^ i ∣ (f S[j]).val := by
              rw [castHom_dvd_val_iff hproj_dvd hi.2]
              simp only [hXt, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjX
              exact hjX
            have hnotmem : j ∉ Y ∩ X t := fun h ↦ hjX (Finset.mem_inter.mp h).2
            rw [decide_eq_false (not_not.mpr hdvd), ih hK.2, Finset.insert_inter_of_notMem hnotmem]
            simp
        · simp only [hjY, ↓reduceIte]
          have hnotmem : j ∉ Y ∩ X t := fun h ↦ hjY (Finset.mem_inter.mp h).1
          rw [List.toFinset_cons, Finset.insert_inter_of_notMem hnotmem]
          exact ih hK.2
    have hTmap : T.map f = (List.finRange S.length).filterMap fun j ↦
        if j ∈ Y then some (f S[j]) else none := by
      have aux_fm : ∀ (K : List (Fin S.length)),
          (K.filterMap fun j ↦ if j ∈ Y then some S[j] else none).map f =
            K.filterMap fun j ↦ if j ∈ Y then some (f S[j]) else none := by
        intro K
        induction K with
        | nil => rfl
        | cons j js ih =>
          rw [List.filterMap_cons, List.filterMap_cons]
          split_ifs
          · rw [List.map_cons, ih]
          · exact ih
      exact aux_fm (List.finRange S.length)
    rw [card_filter_fin_eq_countP (fun z : ZMod (p ^ n.factorization p) ↦ ¬ p ^ i ∣ z.val)
      (T.map f), hTmap, hcount_eq _ (List.nodup_finRange S.length)]
    have hfin : (List.finRange S.length).toFinset = Finset.univ := by
      ext j; simp
    rw [hfin, Finset.univ_inter]
    exact heven t
  · obtain ⟨hS_len, hS_not⟩ := not_hasWeightedZeroSumSubseq_primeFactors_witness hn
    have hlt := (Module.lt_weightedDavenport_iff (R := ZMod n) (M := ZMod n)
      (ZMod.unitPowSet_nonempty n 1)).mpr ⟨_, hS_len, hS_not⟩
    omega

end Section4

end Papers.arxiv_2203_02665

end
