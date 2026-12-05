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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2203_02665.UnitWeightedConstants

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Weighted Zero-Sum Constants for Other Weight Sets (`arXiv:2203.02665`, Section 7)

Formalizes Section 7 of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665`): exact values and
bounds for weighted zero-sum constants over intervals `{1, ..., r}`, odd/even weight sets, and
`k`-th powers of units in prime fields and general finite fields.

## Main declarations

- **Interval weights `A = {1, ..., r}` (Theorem 7.1)**: `weightedDavenport_Icc_one`,
  `weightedConsecZeroSum_Icc_one`, `weightedConsecZeroSum_Icc_one_eq_div`.
- **Odd weight sets for even moduli (Theorems 7.2–7.3)**: `weightedConsecZeroSum_odd_range`,
  `weightedDavenport_odd_singleton_counterexample`,
  `weightedDavenport_odd_singleton_counterexample_twelve`, `weightedDavenport_odd_range`,
  `weightedDavenport_all_odd`.
- **Nonzero even and odd weight sets (Remark 7.4)**:
  `weightedDavenport_and_consec_nonzero_even_of_even`, `weightedDavenport_and_consec_odd_of_odd`,
  `weightedDavenport_and_consec_nonzero_even_of_odd`.
- **`k`-th powers of units and subgroup cosets (Theorem 7.5, Lemma 7.6, Corollaries 7.7–7.8)**:
  `weightedDavenport_unitPowSet_le_of_prime`, `weightedDavenport_unitPowSet_two_three_gt_two`,
  `not_hasWeightedZeroSumSubseq_pair_units_iff`, `not_hasWeightedZeroSumSubseq_pair_field_iff`,
  `three_le_weightedDavenport_field_of_lt_top`, `three_le_weightedDavenport_unitPowSet_prime`.

## Source correspondence

Corresponds to `main.tex`, Section 7 (lines 554–652):
- Theorem 7.1 (lines 560–562): `weightedDavenport_Icc_one`, `weightedConsecZeroSum_Icc_one`,
  `weightedConsecZeroSum_Icc_one_eq_div`.
- Theorem 7.2 (`\label{odd}`, lines 571–573): `weightedConsecZeroSum_odd_range`.
- Theorem 7.3 (lines 585–587, repaired): `weightedDavenport_odd_singleton_counterexample`,
  `weightedDavenport_odd_singleton_counterexample_twelve`, `weightedDavenport_odd_range`,
  `weightedDavenport_all_odd`.
- Remark 7.4 (`\label{half-odd}`, lines 595–600):
  `weightedDavenport_and_consec_nonzero_even_of_even`, `weightedDavenport_and_consec_odd_of_odd`,
  `weightedDavenport_and_consec_nonzero_even_of_odd`.
- Theorem 7.5 (`\label{cubp}`, lines 603–605) & `k = 2` sharpness (line 634):
  `weightedDavenport_unitPowSet_le_of_prime`, `weightedDavenport_unitPowSet_two_three_gt_two`.
- Lemma 7.6 (lines 636–638): `not_hasWeightedZeroSumSubseq_pair_units_iff`,
  `not_hasWeightedZeroSumSubseq_pair_field_iff`.
- Corollary 7.7 (`\label{field}`, lines 640–642): `three_le_weightedDavenport_field_of_lt_top`.
- Corollary 7.8 (lines 644–646): `three_le_weightedDavenport_unitPowSet_prime`.

## Formalization notes

- **Theorem 7.3 (lines 585–593)**: The paper states `{m} ⊆ A ⊆ B` implies `D_A(n) = r + 1` for
  even `n`, `r = v_2(n)`, `m = n / 2^r`, and `B` the odd elements of `ZMod n`. Line 590 produces
  weights `a_i ∈ U(n)` with `2^r ∣ ∑ a_i x_i`, yielding weights `m * a_i ∈ m · U(n)` rather than
  `m`. For `n = 4, m = 1, A = {1}`, `D_{{1}}(4) = 4 ≠ 3` (and for `n = 12, m = 3, A = {3}`,
  `D_{{3}}(12) = 4 ≠ 3`). Replacing `{m} ⊆ A ⊆ B` with `m · U(n) ⊆ A ⊆ B` repairs the theorem
  (`weightedDavenport_odd_range`) and preserves the `A = B` corollary
  (`weightedDavenport_all_odd`).

Note on domain conventions in Remark 7.4 (`\label{half-odd}`, lines 595–600): following the
cited paper Xia–Li (`[X]`, *Ars Combin.* 88, 2008), weight sets of "all even elements" are subsets
of `ZMod n \ {0}` (including `0` collapses `D_A(n) = C_A(n) = 1`), and non-emptiness requires
`n ≥ 4` for even `n` and `n ≥ 3` for odd `n`.
-/

public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

section Helpers

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, T' <+ S.map f → ∃ T, T <+ S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length,
    List.infix_iff_prefix_suffix.mpr ⟨_, List.take_prefix _ _, List.drop_suffix _ _⟩, ?_⟩
  rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

private lemma exists_list_map_eq_of_surjective {α β : Type*} {f : α → β}
    (hf : Function.Surjective f) (S' : List β) :
    ∃ S : List α, S.length = S'.length ∧ S.map f = S' := by
  refine ⟨S'.map (fun y ↦ (hf y).choose), List.length_map _, ?_⟩
  rw [List.map_map]
  conv_rhs => rw [← List.map_id S']
  exact List.map_congr_left fun y _ ↦ (hf y).choose_spec

private lemma sublist_pair_of_lt {α : Type*} :
    ∀ (S : List α) {i j : ℕ} (hij : i < j) (hj : j < S.length), [S[i], S[j]] <+ S
  | [], _, _, _, hj => by simp at hj
  | x :: xs, 0, j + 1, _, hj =>
    List.Sublist.cons_cons x (List.singleton_sublist.mpr (List.getElem_mem (by simpa using hj)))
  | x :: xs, i + 1, j + 1, hij, hj =>
    List.Sublist.cons x (sublist_pair_of_lt xs (by omega) (by simpa using hj))

private lemma getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, hi]

private lemma natCeil_rat_div_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ⌈(n : ℚ) / r⌉₊ = (n + r - 1) / r := by
  set m := (n + r - 1) / r
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_ub : n ≤ m * r := by
    have hdiv : m * r + (n + r - 1) % r = n + r - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n + r - 1) r
    have hmod := Nat.mod_lt (n + r - 1) (by omega : 0 < r)
    omega
  have hm_lb : (m - 1) * r < n := by
    have hmul : m * r ≤ n + r - 1 := Nat.div_mul_le_self (n + r - 1) r
    have hsub : (m - 1) * r + r = m * r := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos]
    omega
  have hle : ⌈(n : ℚ) / r⌉₊ ≤ m := by rw [Nat.ceil_le, div_le_iff₀ hrq]; exact_mod_cast hm_ub
  have hlt : m - 1 < ⌈(n : ℚ) / r⌉₊ := by rw [Nat.lt_ceil, lt_div_iff₀ hrq]; exact_mod_cast hm_lb
  omega

private lemma length_flatMap_replicate {α : Type*} (S : List α) (r : ℕ) :
    (S.flatMap (List.replicate r)).length = S.length * r := by
  induction S with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, add_comm]

private lemma getD_flatMap_replicate {α : Type*} (d : α) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (S : List α) (t : ℕ), t < S.length * r →
      (S.flatMap (List.replicate r)).getD t d = S.getD (t / r) d
  | [], t, ht => by simp at ht
  | x :: xs, t, ht => by
    rw [List.flatMap_cons]
    have hlen : t < (List.replicate r x ++ xs.flatMap (List.replicate r)).length := by
      rw [List.length_append, List.length_replicate, length_flatMap_replicate]
      simp only [List.length_cons, Nat.succ_mul] at ht; omega
    rw [getD_eq_getElem' _ _ hlen]
    by_cases htr : t < r
    · rw [List.getElem_append_left (by simpa using htr), List.getElem_replicate,
        Nat.div_eq_of_lt htr]; simp
    · have hge : r ≤ t := Nat.le_of_not_lt htr
      have ht' : t - r < xs.length * r := by
        simp only [List.length_cons, Nat.succ_mul] at ht; omega
      have hdiv : t / r = (t - r) / r + 1 := by
        conv_lhs => rw [(Nat.sub_add_cancel hge).symm]
        exact Nat.add_div_right (t - r) (by omega)
      rw [List.getElem_append_right (by simpa using hge)]
      have hsub : (xs.flatMap (List.replicate r))[t - (List.replicate r x).length]'(by
          rw [List.length_replicate, length_flatMap_replicate]; omega) =
          (xs.flatMap (List.replicate r)).getD (t - r) d := by
        rw [getD_eq_getElem' _ _ (by rw [length_flatMap_replicate]; exact ht')]; simp
      rw [hsub, getD_flatMap_replicate d r hr xs (t - r) ht', hdiv]; simp

private lemma odd_val_mod_even {n k : ℕ} (heven : Even n) (hk : Odd k) :
    Odd ((k : ZMod n).val) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hk
  · have : NeZero n := ⟨hn⟩
    rw [ZMod.val_natCast, Nat.odd_iff, Nat.mod_mod_of_dvd k (even_iff_two_dvd.mp heven)]
    exact Nat.odd_iff.mp hk

private lemma mul_eq_zero_of_castHom_eq_zero {n d m : ℕ} [NeZero n] (hd : d ∣ n)
    (hdm : d * m = n) {x : ZMod n} (hx : ZMod.castHom hd (ZMod d) x = 0) :
    (m : ZMod n) * x = 0 := by
  have hdvd : d ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
    exact hcast.symm.trans hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (dvd_of_eq hdm.symm) (mul_comm d m ▸ mul_dvd_mul_left m hdvd)

private lemma castHom_odd_mem_unitPowSet {n : ℕ} (hn : n ≠ 0) (heven : Even n) :
    let r := n.factorization 2
    ZMod.castHom (Nat.ordProj_dvd n 2) (ZMod (2 ^ r)) '' {x : ZMod n | Odd x.val} ⊆
      ZMod.unitPowSet (2 ^ r) 1 := by
  intro r
  rintro _ ⟨x, hx, rfl⟩
  have hr_pos : 0 < r :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn (even_iff_two_dvd.mp heven)
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have : NeZero n := ⟨hn⟩
  rw [ZMod.unitPowSet_one_exponent]
  have hcast : ZMod.castHom (Nat.ordProj_dvd n 2) (ZMod (2 ^ r)) x = (x.val : ZMod (2 ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
  have hodd' : Odd (ZMod.castHom (Nat.ordProj_dvd n 2) (ZMod (2 ^ r)) x).val := by
    rw [hcast]
    exact odd_val_mod_even (even_iff_two_dvd.mpr (dvd_pow_self 2 hr_pos.ne')) hx
  have hcop : Nat.Coprime (ZMod.castHom (Nat.ordProj_dvd n 2) (ZMod (2 ^ r)) x).val (2 ^ r) :=
    (Nat.coprime_two_right.mpr hodd').pow_right r
  change IsUnit _
  rw [← ZMod.natCast_zmod_val (ZMod.castHom (Nat.ordProj_dvd n 2) (ZMod (2 ^ r)) x)]
  exact (ZMod.isUnit_iff_coprime _ (2 ^ r)).mpr hcop

private lemma odd_val_neg_of_odd_of_even {n : ℕ} (hodd : Odd n) {x : ZMod n}
    (hx0 : x ≠ 0) (hxe : Even x.val) : Odd (-x).val := by
  have : NeZero n := ⟨by rintro rfl; simp at hodd⟩
  have hlt := ZMod.val_lt x
  have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
  rw [ZMod.neg_val]; simp only [hx0, ↓reduceIte]
  rcases hodd with ⟨a, ha⟩; rcases hxe with ⟨b, hb⟩; exact ⟨a - b, by omega⟩

private lemma even_val_neg_of_odd_of_odd {n : ℕ} (hodd : Odd n) {x : ZMod n}
    (hxo : Odd x.val) : Even (-x).val := by
  have : NeZero n := ⟨by rintro rfl; simp at hodd⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxo
  have hlt := ZMod.val_lt x
  rw [ZMod.neg_val]; simp only [hx0, ↓reduceIte]
  rcases hodd with ⟨a, ha⟩; rcases hxo with ⟨b, hb⟩; exact ⟨a - b, by omega⟩

private lemma hasWeightedZeroSumSubseq_pair_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Set R} {x y : M} :
    ([x, y] : List M).HasWeightedZeroSumSubseq A ↔
      ([x, y] : List M).HasWeightedConsecZeroSum A := by
  refine ⟨fun ⟨T, hne, hsub, hT⟩ ↦ ?_, List.HasWeightedConsecZeroSum.hasWeightedZeroSumSubseq⟩
  cases hsub with
  | cons _ hsub' =>
    rcases List.sublist_singleton.mp hsub' with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨[y], by simp, ⟨[x], [], rfl⟩, hT⟩
  | cons_cons _ hsub' =>
    rcases List.sublist_singleton.mp hsub' with rfl | rfl
    · exact ⟨[x], by simp, ⟨[], [y], rfl⟩, hT⟩
    · exact ⟨[x, y], by simp, List.infix_refl _, hT⟩

end Helpers

/-! ### 1. Interval Weight Sets `A = {1, ..., r}` -/

section IntervalWeights

private lemma weightedConsecZeroSum_Icc_one_le {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) ((Nat.cast : ℕ → ZMod n) '' Set.Icc 1 r) ≤
      (n + r - 1) / r := by
  have : NeZero n := ⟨by omega⟩
  set A : Set (ZMod n) := (Nat.cast : ℕ → ZMod n) '' Set.Icc 1 r
  have hA_ne : A.Nonempty := ⟨(1 : ZMod n), 1, ⟨le_rfl, hr1⟩, Nat.cast_one⟩
  set m := (n + r - 1) / r; have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_ub : n ≤ m * r := by
    have hdiv : m * r + (n + r - 1) % r = n + r - 1 := by rw [mul_comm]; exact Nat.div_add_mod _ r
    have hmod := Nat.mod_lt (n + r - 1) (by omega : 0 < r); omega
  rw [Module.weightedConsecZeroSum_le_iff hA_ne]
  refine ⟨hm_pos, fun S hS ↦ ?_⟩
  let S' : List (ZMod n) := S.flatMap (List.replicate r)
  have hS'_len : S'.length = m * r := by rw [length_flatMap_replicate, hS]
  have hC1 : Module.weightedConsecZeroSum (ZMod n) (ZMod n) {1} ≤ S'.length := by
    rw [ZMod.weightedConsecZeroSum_one n, hS'_len]; exact hm_ub
  obtain ⟨T', hT'ne, ⟨L', R', hLR'⟩, hT'wzs⟩ :=
    Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le (Set.singleton_nonempty 1) hC1
  rw [List.isWeightedZeroSum_singleton_one] at hT'wzs
  let p := L'.length; let q := L'.length + T'.length
  have hT'pos : 0 < T'.length := List.length_pos_iff.mpr hT'ne
  have hpq : p < q := by dsimp [p, q]; omega
  have hq_le : q ≤ m * r := by
    have hlen := congrArg List.length hLR'
    simp only [List.length_append, hS'_len] at hlen; dsimp [q]; omega
  have hT'_eq : T' = (S'.drop p).take (q - p) := by
    have hsub : q - p = T'.length := by dsimp [p, q]; omega
    rw [hsub, ← hLR', List.append_assoc, List.drop_left, List.take_left]
  have hT'_sum : ∑ t ∈ Finset.Ico p q, S.getD (t / r) 0 = 0 := by
    trans T'.sum
    · rw [← Fin.sum_univ_getElem, Finset.sum_Ico_eq_sum_range]
      have hlen_qp : T'.length = q - p := by dsimp [p, q]; omega
      refine Eq.symm ((Fintype.sum_equiv (finCongr hlen_qp) _
        (fun k : Fin (q - p) ↦ S.getD ((p + k.1) / r) 0) fun k ↦ ?_).trans
        (Fin.sum_univ_eq_sum_range (fun k ↦ S.getD ((p + k) / r) 0) (q - p)))
      have htk : p + k.1 < S.length * r := by rw [hS]; omega
      have htk' : p + k.1 < S'.length := by rw [hS'_len, ← hS]; exact htk
      simp only [finCongr_apply, Fin.val_cast]
      trans S'[p + k.1]'htk'
      · conv_lhs => simp only [hT'_eq, List.getElem_take, List.getElem_drop]
      · rw [← getD_eq_getElem' S' 0 htk']; exact getD_flatMap_replicate 0 r hr1 S (p + k.1) htk
    · exact hT'wzs
  let i₀ := p / r; let i₁ := (q - 1) / r
  have hi₀_le : i₀ ≤ i₁ := Nat.div_le_div_right (by omega)
  have hi₁_lt : i₁ < S.length := by rw [hS]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  let T := (S.drop i₀).take (i₁ + 1 - i₀)
  have hT_len : T.length = i₁ + 1 - i₀ := by
    simp only [T, List.length_take, List.length_drop]; omega
  let c : ℕ → ℕ := fun j ↦ ((Finset.Ico p q).filter fun t ↦ t / r = j).card
  have hc_bounds : ∀ j ∈ Finset.Icc i₀ i₁, 1 ≤ c j ∧ c j ≤ r := by
    intro j hj; rw [Finset.mem_Icc] at hj
    constructor
    · refine Finset.card_pos.mpr ⟨max p (j * r), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, ?_⟩⟩
      · have h1 : i₁ * r ≤ q - 1 := by rw [mul_comm]; exact Nat.mul_div_le (q - 1) r
        have h2 : j * r ≤ i₁ * r := Nat.mul_le_mul_right r hj.2
        exact ⟨le_max_left _ _, max_lt hpq (by omega)⟩
      · have hp_lt : p < (j + 1) * r := by
          have hdiv : i₀ * r + p % r = p := by rw [mul_comm]; exact Nat.div_add_mod p r
          have hmod := Nat.mod_lt p (by omega : 0 < r)
          have h1 : p < (i₀ + 1) * r := by rw [Nat.add_one_mul]; omega
          exact h1.trans_le (Nat.mul_le_mul_right r (Nat.succ_le_succ hj.1))
        exact Nat.div_eq_of_lt_le (le_max_right _ _)
          (max_lt hp_lt (by rw [Nat.add_one_mul]; omega))
    · have hsub : ((Finset.Ico p q).filter fun t ↦ t / r = j) ⊆
          Finset.Ico (j * r) ((j + 1) * r) := fun t ht ↦ by
        rw [Finset.mem_filter] at ht
        have hdiv : j * r + t % r = t := by rw [← ht.2, mul_comm]; exact Nat.div_add_mod t r
        have hmod := Nat.mod_lt t (by omega : 0 < r)
        rw [Finset.mem_Ico, Nat.add_one_mul]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico, Nat.add_one_mul]; omega)
  refine ⟨T, List.length_pos_iff.mp (by omega),
    List.infix_iff_prefix_suffix.mpr ⟨S.drop i₀, List.take_prefix _ _, List.drop_suffix _ _⟩,
    fun k ↦ ((c (i₀ + k.1) : ℕ) : ZMod n),
    fun k ↦ ⟨c (i₀ + k.1), hc_bounds _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩, ?_⟩
  have hmaps : ∀ t ∈ Finset.Ico p q, t / r ∈ Finset.Icc i₀ i₁ := fun t ht ↦ by
    rw [Finset.mem_Ico] at ht
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right ht.1, Nat.div_le_div_right (by omega)⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun t ↦ S.getD (t / r) 0)
  rw [hT'_sum] at hfib
  have hsum_j : ∑ j ∈ Finset.Icc i₀ i₁, ((c j : ℕ) : ZMod n) * S.getD j 0 = 0 := by
    trans ∑ j ∈ Finset.Icc i₀ i₁, ∑ t ∈ (Finset.Ico p q).filter (· / r = j), S.getD (t / r) 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : ∑ t ∈ (Finset.Ico p q).filter (· / r = j), S.getD (t / r) 0 =
          ∑ _t ∈ (Finset.Ico p q).filter (· / r = j), S.getD j 0 :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    · exact hfib
  trans ∑ j ∈ Finset.Icc i₀ i₁, ((c j : ℕ) : ZMod n) * S.getD j 0
  · change _ = ∑ j ∈ Finset.Ico i₀ (i₁ + 1), ((c j : ℕ) : ZMod n) * S.getD j 0
    rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (finCongr hT_len) _ _ fun k ↦ ?_
    have hk_lt : i₀ + k.1 < S.length := by omega
    have hTk : T[k] = S[i₀ + k.1]'hk_lt := by
      simp only [T, Fin.getElem_fin, List.getElem_take, List.getElem_drop]
    simp only [smul_eq_mul, finCongr_apply, Fin.val_cast]
    rw [hTk, getD_eq_getElem' S 0 hk_lt]
  · exact hsum_j

/-- For `1 ≤ r < n` and `A = {1, ..., r} ⊆ ZMod n`, the `A`-weighted Davenport constant satisfies
`D_A(n) = ⌈n / r⌉`. -/
theorem weightedDavenport_Icc_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    let A : Set (ZMod n) := (Nat.cast : ℕ → ZMod n) '' Set.Icc 1 r
    Module.weightedDavenport (ZMod n) (ZMod n) A = ⌈(n : ℚ) / r⌉₊ := by
  intro A
  have : NeZero n := ⟨by omega⟩
  have hA_ne : A.Nonempty := ⟨(1 : ZMod n), 1, ⟨le_rfl, hr1⟩, Nat.cast_one⟩
  set m := (n + r - 1) / r
  have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_lb : (m - 1) * r < n := by
    have hmul : m * r ≤ n + r - 1 := Nat.div_mul_le_self (n + r - 1) r
    have hsub : (m - 1) * r + r = m * r := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos]
    omega
  rw [natCeil_rat_div_eq (by omega) hr1]
  apply le_antisymm
  · exact (Module.weightedDavenport_le_weightedConsecZeroSum (ZMod n) (ZMod n) hA_ne).trans
      (weightedConsecZeroSum_Icc_one_le hr1 hrn)
  · suffices hlt : m - 1 < Module.weightedDavenport (ZMod n) (ZMod n) A by omega
    rw [Module.lt_weightedDavenport_iff hA_ne]
    refine ⟨List.replicate (m - 1) (1 : ZMod n), List.length_replicate, ?_⟩
    rintro ⟨T, hTne, hTsub, a, ha, hsum⟩
    have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
    have hTle : T.length ≤ m - 1 := by simpa using hTsub.length_le
    have hTone : ∀ i : Fin T.length, T[i] = 1 := fun i ↦
      List.eq_of_mem_replicate (hTsub.subset (List.getElem_mem i.2))
    choose k hk hka using fun i : Fin T.length ↦ ha i
    have hsum_nat : ((∑ i : Fin T.length, k i : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [hka i, hTone i, smul_eq_mul, mul_one]).trans hsum
    have hdvd : n ∣ ∑ i : Fin T.length, k i := (ZMod.natCast_eq_zero_iff _ n).mp hsum_nat
    have hpos : 0 < ∑ i : Fin T.length, k i := by
      have h1 : ∑ _i : Fin T.length, 1 ≤ ∑ i : Fin T.length, k i :=
        Finset.sum_le_sum fun i _ ↦ (hk i).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    have hlt_n : ∑ i : Fin T.length, k i < n := by
      have h2 : ∑ i : Fin T.length, k i ≤ ∑ _i : Fin T.length, r :=
        Finset.sum_le_sum fun i _ ↦ (hk i).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      exact h2.trans_lt ((Nat.mul_le_mul_right r hTle).trans_lt hm_lb)
    exact Nat.not_dvd_of_pos_of_lt hpos hlt_n hdvd

/-- For `1 ≤ r < n` and `A = {1, ..., r} ⊆ ZMod n`, the consecutive `A`-weighted zero-sum
constant satisfies `C_A(n) = ⌈n / r⌉`. -/
theorem weightedConsecZeroSum_Icc_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    let A : Set (ZMod n) := (Nat.cast : ℕ → ZMod n) '' Set.Icc 1 r
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = ⌈(n : ℚ) / r⌉₊ := by
  intro A
  have : NeZero n := ⟨by omega⟩
  have hA_ne : A.Nonempty := ⟨(1 : ZMod n), 1, ⟨le_rfl, hr1⟩, Nat.cast_one⟩
  apply le_antisymm
  · rw [natCeil_rat_div_eq (by omega) hr1]
    exact weightedConsecZeroSum_Icc_one_le hr1 hrn
  · rw [← weightedDavenport_Icc_one hr1 hrn]
    exact Module.weightedDavenport_le_weightedConsecZeroSum (ZMod n) (ZMod n) hA_ne

/-- Natural-number division form of the interval-weight consecutive zero-sum constant:
for `1 ≤ r < n`, `C_{{1, ..., r}}(n) = (n + r - 1) / r`. -/
theorem weightedConsecZeroSum_Icc_one_eq_div {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    let A : Set (ZMod n) := (Nat.cast : ℕ → ZMod n) '' Set.Icc 1 r
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = (n + r - 1) / r :=
  (weightedConsecZeroSum_Icc_one hr1 hrn).trans (natCeil_rat_div_eq (by omega) hr1)

end IntervalWeights

/-! ### 2. Odd Weight Sets for Even Moduli -/

section OddWeightsEvenModulus

/-- For even `n ≠ 0` with `r = v_2(n)`, `m = n / 2^r`, and `B` the set of odd elements of
`ZMod n`, any weight set `A` satisfying `m ∈ A` and `A ⊆ B` has `C_A(n) = 2^r`. -/
theorem weightedConsecZeroSum_odd_range {n : ℕ} (hn : n ≠ 0) (heven : Even n)
    {A : Set (ZMod n)}
    (hm : ((n / 2 ^ n.factorization 2 : ℕ) : ZMod n) ∈ A)
    (hAB : A ⊆ {x : ZMod n | Odd x.val}) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = 2 ^ n.factorization 2 := by
  have : NeZero n := ⟨hn⟩
  set r := n.factorization 2
  set m := n / 2 ^ r
  set B : Set (ZMod n) := {x : ZMod n | Odd x.val}
  have h2r_dvd : 2 ^ r ∣ n := Nat.ordProj_dvd n 2
  have hm2r : 2 ^ r * m = n := Nat.mul_div_cancel' h2r_dvd
  have h2r_ne : 2 ^ r ≠ 0 := pow_ne_zero r (by decide)
  have : NeZero (2 ^ r) := ⟨h2r_ne⟩
  let f : ZMod n →+* ZMod (2 ^ r) := ZMod.castHom h2r_dvd (ZMod (2 ^ r))
  have hA_ne : A.Nonempty := ⟨(m : ZMod n), hm⟩
  have hB_ne : B.Nonempty := hA_ne.mono hAB
  have hupper : Module.weightedConsecZeroSum (ZMod n) (ZMod n) {(m : ZMod n)} ≤ 2 ^ r := by
    rw [Module.weightedConsecZeroSum_le_iff (Set.singleton_nonempty _)]
    refine ⟨pow_pos (by omega) r, fun S hS ↦ ?_⟩
    have hC1 : Module.weightedConsecZeroSum (ZMod (2 ^ r)) (ZMod (2 ^ r)) {1} ≤
        (S.map f).length := by rw [ZMod.weightedConsecZeroSum_one (2 ^ r), List.length_map, hS]
    obtain ⟨T', hT'ne, hT'inf, hT'wzs⟩ :=
      Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le (Set.singleton_nonempty 1) hC1
    rw [List.isWeightedZeroSum_singleton_one] at hT'wzs
    obtain ⟨T, hTinf, hTmap⟩ := exists_infix_of_infix_map f hT'inf
    have hTne : T ≠ [] := fun h ↦ hT'ne (by rw [← hTmap, h, List.map_nil])
    have hmsum : (m : ZMod n) * T.sum = 0 :=
      mul_eq_zero_of_castHom_eq_zero h2r_dvd hm2r (by rw [map_list_sum, hTmap, hT'wzs])
    refine ⟨T, hTne, hTinf, fun _ ↦ (m : ZMod n), fun _ ↦ Set.mem_singleton _, ?_⟩
    simpa [smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_getElem] using hmsum
  have hlower : 2 ^ r ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) B := by
    have hC_unit : 2 ^ r ≤
        Module.weightedConsecZeroSum (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1) := by
      have hΩ : Ω (2 ^ r) = r := ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two
      simpa [hΩ] using ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow (2 ^ r) h2r_ne
    have hlt_u : 2 ^ r - 1 <
        Module.weightedConsecZeroSum (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1) := by
      have : 0 < 2 ^ r := pow_pos (by omega) r; omega
    obtain ⟨S', hS'_len, hS'_no⟩ :=
      (Module.lt_weightedConsecZeroSum_iff (ZMod.unitPowSet_nonempty (2 ^ r) 1)).mp hlt_u
    obtain ⟨S, hS_len, hS_map⟩ :=
      exists_list_map_eq_of_surjective (ZMod.castHom_surjective h2r_dvd) S'
    have hS_no : ¬ S.HasWeightedConsecZeroSum B := fun h ↦
      hS'_no (hS_map ▸ h.map_ringHom f (castHom_odd_mem_unitPowSet hn heven))
    have hlt_B := (Module.lt_weightedConsecZeroSum_iff hB_ne).mpr ⟨S, hS_len.trans hS'_len, hS_no⟩
    omega
  have h1 := Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) hA_ne hAB
  have h2 := Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) (Set.singleton_nonempty _)
    (Set.singleton_subset_iff.mpr hm)
  omega

/-- At `n = 4` (`v_2(4) = 2`, `m = 1`), the singleton weight set `A = {1}` is contained in the odd
elements `B` of `ZMod 4` and contains `m`, yet `D_A(4) = 4 ≠ v_2(4) + 1`. -/
theorem weightedDavenport_odd_singleton_counterexample :
    let B : Set (ZMod 4) := {x : ZMod 4 | Odd x.val}
    let A : Set (ZMod 4) := {(1 : ZMod 4)}
    ((4 / 2 ^ (4 : ℕ).factorization 2 : ℕ) : ZMod 4) ∈ A ∧ A ⊆ B ∧
      Module.weightedDavenport (ZMod 4) (ZMod 4) A = 4 ∧
      Module.weightedDavenport (ZMod 4) (ZMod 4) A ≠ (4 : ℕ).factorization 2 + 1 := by
  intro B A
  have hfac : (4 : ℕ).factorization 2 = 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hm_mem : ((4 / 2 ^ (4 : ℕ).factorization 2 : ℕ) : ZMod 4) ∈ A := by rw [hfac]; simp [A]
  have hAB : A ⊆ B := by rintro x rfl; exact ⟨0, by decide⟩
  have hD4 : Module.weightedDavenport (ZMod 4) (ZMod 4) A = 4 := by
    have hA_ne : A.Nonempty := Set.singleton_nonempty 1
    apply le_antisymm
    · exact (Module.weightedDavenport_le_card (ZMod 4) (ZMod 4) hA_ne).trans_eq (Nat.card_zmod 4)
    · suffices 3 < Module.weightedDavenport (ZMod 4) (ZMod 4) A by omega
      rw [Module.lt_weightedDavenport_iff hA_ne]
      refine ⟨[1, 1, 1], rfl, ?_⟩
      rw [List.hasWeightedZeroSumSubseq_singleton_one]
      rintro ⟨T, hTne, hTsub, hTsum⟩
      have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
      have hTle : T.length ≤ 3 := by simpa using hTsub.length_le
      have hTrep : T = List.replicate T.length (1 : ZMod 4) :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by simpa using hTsub.subset hx⟩
      rw [hTrep, List.sum_replicate, nsmul_one, ZMod.natCast_eq_zero_iff] at hTsum
      exact Nat.not_dvd_of_pos_of_lt hTpos (by omega) hTsum
  exact ⟨hm_mem, hAB, hD4, by rw [hD4, hfac]; omega⟩

/-- At `n = 12` (`v_2(12) = 2`, `m = 3`), the singleton weight set `A = {3}` is contained in the
odd elements `B` of `ZMod 12` and contains `m`, yet `D_A(12) = 4 ≠ v_2(12) + 1`. -/
theorem weightedDavenport_odd_singleton_counterexample_twelve :
    let B : Set (ZMod 12) := {x : ZMod 12 | Odd x.val}
    let A : Set (ZMod 12) := {(3 : ZMod 12)}
    ((12 / 2 ^ (12 : ℕ).factorization 2 : ℕ) : ZMod 12) ∈ A ∧ A ⊆ B ∧
      Module.weightedDavenport (ZMod 12) (ZMod 12) A = 4 ∧
      Module.weightedDavenport (ZMod 12) (ZMod 12) A ≠ (12 : ℕ).factorization 2 + 1 := by
  intro B A
  have hfac : (12 : ℕ).factorization 2 = 2 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three]; simp
  have hm_mem : ((12 / 2 ^ (12 : ℕ).factorization 2 : ℕ) : ZMod 12) ∈ A := by rw [hfac]; simp [A]
  have hAB : A ⊆ B := by rintro x rfl; exact ⟨1, by decide⟩
  have hA_ne : A.Nonempty := Set.singleton_nonempty 3
  have hD : Module.weightedDavenport (ZMod 12) (ZMod 12) A = 4 := by
    apply le_antisymm
    · have hC : Module.weightedConsecZeroSum (ZMod 12) (ZMod 12) A = 4 := by
        simpa [hfac] using
          weightedConsecZeroSum_odd_range (n := 12) (by decide) ⟨6, rfl⟩ hm_mem hAB
      exact (Module.weightedDavenport_le_weightedConsecZeroSum
        (ZMod 12) (ZMod 12) hA_ne).trans_eq hC
    · suffices 3 < Module.weightedDavenport (ZMod 12) (ZMod 12) A by omega
      rw [Module.lt_weightedDavenport_iff hA_ne]
      refine ⟨[1, 1, 1], rfl, ?_⟩
      rintro ⟨T, hTne, hTsub, a, ha, hsum⟩
      have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
      have hTle : T.length ≤ 3 := by simpa using hTsub.length_le
      have h3T : ((3 * T.length : ℕ) : ZMod 12) = 0 := by
        rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul, ← Fintype.card_fin T.length,
          ← Finset.card_univ, ← Finset.sum_const]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
        have hai : a i = 3 := Set.mem_singleton_iff.mp (ha i)
        have hTi : T[i] = 1 := by simpa using hTsub.subset (List.getElem_mem i.2)
        rw [hai, hTi, smul_eq_mul, mul_one]; rfl
      rw [ZMod.natCast_eq_zero_iff] at h3T
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h3T
  exact ⟨hm_mem, hAB, hD, by rw [hD, hfac]; omega⟩

/-- For even `n ≠ 0` with `r = v_2(n)`, `m = n / 2^r`, `B` the set of odd elements of `ZMod n`,
and `M₀ = m · U(n)`, any weight set `A` with `M₀ ⊆ A ⊆ B` satisfies `D_A(n) = r + 1`. -/
theorem weightedDavenport_odd_range {n : ℕ} (hn : n ≠ 0) (heven : Even n)
    {A : Set (ZMod n)}
    (hM₀ : {((n / 2 ^ n.factorization 2 : ℕ) : ZMod n) * u | u ∈ ZMod.unitPowSet n 1} ⊆ A)
    (hAB : A ⊆ {x : ZMod n | Odd x.val}) :
    Module.weightedDavenport (ZMod n) (ZMod n) A = n.factorization 2 + 1 := by
  have : NeZero n := ⟨hn⟩
  set r := n.factorization 2; set m := n / 2 ^ r
  set B : Set (ZMod n) := {x : ZMod n | Odd x.val}
  set M₀ : Set (ZMod n) := {(m : ZMod n) * u | u ∈ ZMod.unitPowSet n 1}
  have h2r_dvd : 2 ^ r ∣ n := Nat.ordProj_dvd n 2
  have hm2r : 2 ^ r * m = n := Nat.mul_div_cancel' h2r_dvd
  have h2r_ne : 2 ^ r ≠ 0 := pow_ne_zero r (by decide)
  have : NeZero (2 ^ r) := ⟨h2r_ne⟩
  let f : ZMod n →+* ZMod (2 ^ r) := ZMod.castHom h2r_dvd (ZMod (2 ^ r))
  have hM₀_ne : M₀.Nonempty := ⟨(m : ZMod n) * 1, 1, ZMod.one_mem_unitPowSet n 1, rfl⟩
  have hA_ne : A.Nonempty := hM₀_ne.mono hM₀; have hB_ne : B.Nonempty := hA_ne.mono hAB
  have hD_2r :
      Module.weightedDavenport (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1) =
        r + 1 := by
    have hΩ : Ω (2 ^ r) = r := ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two
    simpa [hΩ] using weightedDavenport_unitPowSet_one h2r_ne
  have hupper : Module.weightedDavenport (ZMod n) (ZMod n) M₀ ≤ r + 1 := by
    rw [Module.weightedDavenport_le_iff hM₀_ne]
    refine ⟨Nat.succ_pos r, fun S hS ↦ ?_⟩
    have hlen :
        Module.weightedDavenport (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1) ≤
          (S.map f).length := by rw [hD_2r, List.length_map, hS]
    obtain ⟨T', hT'ne, hT'sub, b, hb, hsum'⟩ :=
      Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le
        (ZMod.unitPowSet_nonempty (2 ^ r) 1) hlen
    obtain ⟨T, hTsub, hTmap⟩ := exists_sublist_of_sublist_map f hT'sub
    have hTne : T ≠ [] := fun h ↦ hT'ne (by rw [← hTmap, h, List.map_nil])
    have himg : f '' ZMod.unitPowSet n 1 = ZMod.unitPowSet (2 ^ r) 1 :=
      ZMod.castHom_image_unitPowSet_eq h2r_dvd
    have hTlen : T.length = T'.length := by rw [← hTmap, List.length_map]
    choose u hu hfu using fun i : Fin T.length ↦
      show b (i.cast hTlen) ∈ f '' ZMod.unitPowSet n 1 from himg.symm ▸ hb (i.cast hTlen)
    have hfsum : f (∑ i : Fin T.length, u i * T[i]) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hfu i]).trans ?_
      refine (Fintype.sum_equiv (finCongr hTlen) _
        (fun j : Fin T'.length ↦ b j • T'[j]) fun i ↦ ?_).trans hsum'
      have hTi : T'[i.cast hTlen] = f T[i] := by
        have h1 : (T.map f)[i.1]'(by rw [List.length_map]; exact i.2) = f T[i] :=
          List.getElem_map _
        rw [← h1]; simp [hTmap]
      simp only [smul_eq_mul, finCongr_apply]; rw [hTi]
    refine ⟨T, hTne, hTsub, fun i ↦ (m : ZMod n) * u i, fun i ↦ ⟨u i, hu i, rfl⟩, ?_⟩
    have hfactor : ∑ i : Fin T.length, ((m : ZMod n) * u i) • T[i] =
        (m : ZMod n) * ∑ i : Fin T.length, u i * T[i] := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_assoc]
    exact hfactor.trans (mul_eq_zero_of_castHom_eq_zero h2r_dvd hm2r hfsum)
  have hlower : r + 1 ≤ Module.weightedDavenport (ZMod n) (ZMod n) B := by
    obtain ⟨S', hS'_len, hS'_no⟩ :=
      (Module.lt_weightedDavenport_iff (ZMod.unitPowSet_nonempty (2 ^ r) 1)).mp (by omega :
        r < Module.weightedDavenport (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1))
    obtain ⟨S, hS_len, hS_map⟩ :=
      exists_list_map_eq_of_surjective (ZMod.castHom_surjective h2r_dvd) S'
    have hS_no : ¬ S.HasWeightedZeroSumSubseq B := fun h ↦
      hS'_no (hS_map ▸ h.map_ringHom f (castHom_odd_mem_unitPowSet hn heven))
    have hlt_B := (Module.lt_weightedDavenport_iff hB_ne).mpr ⟨S, hS_len.trans hS'_len, hS_no⟩
    omega
  have h1 := Module.weightedDavenport_antitone (ZMod n) (ZMod n) hA_ne hAB
  have h2 := Module.weightedDavenport_antitone (ZMod n) (ZMod n) hM₀_ne hM₀
  omega

/-- For even `n ≠ 0` and `B` the set of all odd elements of `ZMod n`, `D_B(n) = v_2(n) + 1`. -/
theorem weightedDavenport_all_odd {n : ℕ} (hn : n ≠ 0) (heven : Even n) :
    Module.weightedDavenport (ZMod n) (ZMod n) {x : ZMod n | Odd x.val} =
      n.factorization 2 + 1 := by
  have : NeZero n := ⟨hn⟩
  set r := n.factorization 2
  set m := n / 2 ^ r
  refine weightedDavenport_odd_range hn heven ?_ Set.Subset.rfl
  rintro _ ⟨u, hu, rfl⟩
  have hm2r : 2 ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have hpow : 2 ^ (r + 1) ∣ n := by
      rw [pow_succ, ← hm2r]; exact mul_dvd_mul_left (2 ^ r) (Nat.dvd_of_mod_eq_zero (by omega))
    exact Nat.pow_succ_factorization_not_dvd hn Nat.prime_two hpow
  have hu_odd : Odd u.val := by
    rw [ZMod.unitPowSet_one_exponent] at hu
    have hcop : Nat.Coprime u.val n := (ZMod.isUnit_iff_coprime u.val n).mp (by simpa using hu)
    exact Nat.coprime_two_right.mp (hcop.coprime_dvd_right (even_iff_two_dvd.mp heven))
  have hcast : (m : ZMod n) * u = ((m * u.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast]
  exact odd_val_mod_even heven (hm_odd.mul hu_odd)

end OddWeightsEvenModulus

/-! ### 3. Nonzero Even and Odd Weight Sets -/

section HalfOddRemark

/-- For even `n ≥ 4` and `A` the set of nonzero even elements of `ZMod n`,
`D_A(n) = C_A(n) = 2`. -/
theorem weightedDavenport_and_consec_nonzero_even_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    let A : Set (ZMod n) := {x : ZMod n | x ≠ 0 ∧ Even x.val}
    Module.weightedDavenport (ZMod n) (ZMod n) A = 2 ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = 2 := by
  intro A
  have : NeZero n := ⟨by omega⟩
  rcases heven with ⟨k, hk⟩
  have hk_ge : 2 ≤ k := by omega
  have hnk : 2 * k = n := by omega
  have h2_mem : (2 : ZMod n) ∈ A := by
    have hval : (2 : ZMod n).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (a := 2) (n := n) (by omega)
    refine ⟨fun h ↦ by have := congrArg ZMod.val h; rw [hval, ZMod.val_zero] at this; omega, ?_⟩
    rw [hval]; exact ⟨1, rfl⟩
  have hA_ne : A.Nonempty := ⟨2, h2_mem⟩
  have hlower : 2 ≤ Module.weightedDavenport (ZMod n) (ZMod n) A := by
    suffices 1 < Module.weightedDavenport (ZMod n) (ZMod n) A by omega
    rw [Module.lt_weightedDavenport_iff hA_ne]
    refine ⟨[1], rfl, ?_⟩
    simp only [List.hasWeightedZeroSumSubseq_singleton, smul_eq_mul, mul_one]
    rintro ⟨a, ha, rfl⟩; exact ha.1 rfl
  have hupper : Module.weightedConsecZeroSum (ZMod n) (ZMod n) A ≤ 2 := by
    rw [Module.weightedConsecZeroSum_le_iff hA_ne]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
    · simp at hS
    · simp at hS
    · rw [List.hasWeightedConsecZeroSum_pair]
      have h2dvd : ∀ u : ZMod n, k ∣ u.val → (2 : ZMod n) • u = 0 := fun u hku ↦ by
        rw [smul_eq_mul, ← ZMod.natCast_zmod_val u, ← Nat.cast_ofNat, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff]
        exact dvd_trans (dvd_of_eq hnk.symm) (mul_dvd_mul_left 2 hku)
      by_cases hkx : k ∣ x.val
      · exact Or.inl ⟨2, h2_mem, h2dvd x hkx⟩
      · by_cases hky : k ∣ y.val
        · exact Or.inr (Or.inl ⟨2, h2_mem, h2dvd y hky⟩)
        · right; right
          let r₁ := x.val % k; let r₂ := y.val % k
          have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h ↦ hkx (Nat.dvd_of_mod_eq_zero h)
          have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h ↦ hky (Nat.dvd_of_mod_eq_zero h)
          have hr₁_lt : r₁ < k := Nat.mod_lt x.val (by omega)
          have hr₂_lt : r₂ < k := Nat.mod_lt y.val (by omega)
          have hmem : ∀ r : ℕ, 0 < r → r < k → ((2 * r : ℕ) : ZMod n) ∈ A := fun r hr0 hrk ↦ by
            have hv : ((2 * r : ℕ) : ZMod n).val = 2 * r := ZMod.val_natCast_of_lt (by omega)
            exact ⟨fun h ↦ by have := congrArg ZMod.val h; rw [hv, ZMod.val_zero] at this; omega,
              by rw [hv]; exact ⟨r, by omega⟩⟩
          refine ⟨((2 * r₂ : ℕ) : ZMod n), hmem r₂ hr₂_pos hr₂_lt,
            ((2 * (k - r₁) : ℕ) : ZMod n), hmem (k - r₁) (by omega) (by omega), ?_⟩
          have hsum_dvd : 2 * k ∣ 2 * r₂ * x.val + 2 * (k - r₁) * y.val := by
            have hx_div := Nat.div_add_mod x.val k; have hy_div := Nat.div_add_mod y.val k
            have hsub : r₁ + (k - r₁) = k := Nat.add_sub_of_le hr₁_lt.le
            refine ⟨r₂ * (x.val / k) + (k - r₁) * (y.val / k) + r₂, ?_⟩
            calc
              2 * r₂ * x.val + 2 * (k - r₁) * y.val
                  = 2 * r₂ * (k * (x.val / k) + r₁) + 2 * (k - r₁) * (k * (y.val / k) + r₂) := by
                      rw [hx_div, hy_div]
              _ = 2 * k * (r₂ * (x.val / k) + (k - r₁) * (y.val / k)) +
                    2 * r₂ * (r₁ + (k - r₁)) := by ring
              _ = 2 * k * (r₂ * (x.val / k) + (k - r₁) * (y.val / k) + r₂) := by rw [hsub]; ring
          have hzero : ((2 * r₂ * x.val + 2 * (k - r₁) * y.val : ℕ) : ZMod n) = 0 :=
            (ZMod.natCast_eq_zero_iff _ n).mpr (dvd_trans (dvd_of_eq hnk.symm) hsum_dvd)
          simpa [smul_eq_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hzero
    · simp at hS
  have hDC := Module.weightedDavenport_le_weightedConsecZeroSum (ZMod n) (ZMod n) hA_ne
  exact ⟨by omega, by omega⟩

private lemma hasWeightedConsecZeroSum_triple_odd_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∀ N : ℕ, ∀ x y z : ZMod n, x.val + y.val + z.val = N →
      ([x, y, z] : List (ZMod n)).HasWeightedConsecZeroSum {w : ZMod n | Odd w.val} := by
  have : NeZero n := ⟨by omega⟩
  set A : Set (ZMod n) := {w : ZMod n | Odd w.val}
  have h1_val : (1 : ZMod n).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (a := 1) (n := n) (by omega)
  have hA_ne : A.Nonempty := ⟨1, by change Odd (1 : ZMod n).val; rw [h1_val]; exact odd_one⟩
  have h2_unit : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x y z hN
    by_cases hx0 : x = 0; · exact List.hasWeightedConsecZeroSum_of_zero_mem hA_ne (by simp [hx0])
    by_cases hy0 : y = 0; · exact List.hasWeightedConsecZeroSum_of_zero_mem hA_ne (by simp [hy0])
    by_cases hz0 : z = 0; · exact List.hasWeightedConsecZeroSum_of_zero_mem hA_ne (by simp [hz0])
    have hpos : ∀ w : ZMod n, w ≠ 0 → 0 < w.val := fun w hw ↦
      Nat.pos_of_ne_zero fun h ↦ hw ((ZMod.val_eq_zero w).mp h)
    have hx_pos := hpos x hx0; have hy_pos := hpos y hy0; have hz_pos := hpos z hz0
    have hpair_opp : ∀ u v : ZMod n, u ≠ 0 → v ≠ 0 →
        (Odd u.val ∧ Even v.val ∨ Even u.val ∧ Odd v.val) →
        ([u, v] : List (ZMod n)).IsWeightedZeroSum A := fun u v hu0 hv0 hpar ↦ by
      rw [List.isWeightedZeroSum_pair]
      rcases hpar with ⟨huo, hve⟩ | ⟨hue, hvo⟩
      · exact ⟨-v, odd_val_neg_of_odd_of_even hodd hv0 hve, u, huo, by simp [smul_eq_mul]; ring⟩
      · exact ⟨v, hvo, -u, odd_val_neg_of_odd_of_even hodd hu0 hue, by simp [smul_eq_mul]; ring⟩
    rcases Nat.even_or_odd x.val with hxe | hxo <;>
      rcases Nat.even_or_odd y.val with hye | hyo <;>
      rcases Nat.even_or_odd z.val with hze | hzo
    · rcases hxe with ⟨x', hx'⟩; rcases hye with ⟨y', hy'⟩; rcases hze with ⟨z', hz'⟩
      let x₁ : ZMod n := x'; let y₁ : ZMod n := y'; let z₁ : ZMod n := z'
      have hx₁_val : x₁.val = x' := ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)
      have hy₁_val : y₁.val = y' := ZMod.val_natCast_of_lt (by have := ZMod.val_lt y; omega)
      have hz₁_val : z₁.val = z' := ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)
      have hih := ih _ (by omega) x₁ y₁ z₁ rfl
      have h2mul : ∀ (w : ZMod n) (w' : ℕ), w.val = w' + w' → (2 : ZMod n) * (w' : ZMod n) = w :=
        fun w w' hw ↦ by rw [← ZMod.natCast_zmod_val w, hw, ← two_mul, Nat.cast_mul]; simp
      have hmap : [x₁, y₁, z₁].map (fun w ↦ (h2_unit.unit : ZMod n) * w) = [x, y, z] := by
        simp [x₁, y₁, z₁, h2mul x x' hx', h2mul y y' hy', h2mul z z' hz']
      rw [← hmap]
      exact (List.hasWeightedConsecZeroSum_map_mul_unit_iff h2_unit.unit).mpr hih
    · exact ⟨[y, z], by simp, ⟨[x], [], rfl⟩, hpair_opp y z hy0 hz0 (Or.inr ⟨hye, hzo⟩)⟩
    · exact ⟨[x, y], by simp, ⟨[], [z], rfl⟩, hpair_opp x y hx0 hy0 (Or.inr ⟨hxe, hyo⟩)⟩
    · exact ⟨[x, y], by simp, ⟨[], [z], rfl⟩, hpair_opp x y hx0 hy0 (Or.inr ⟨hxe, hyo⟩)⟩
    · exact ⟨[x, y], by simp, ⟨[], [z], rfl⟩, hpair_opp x y hx0 hy0 (Or.inl ⟨hxo, hye⟩)⟩
    · exact ⟨[x, y], by simp, ⟨[], [z], rfl⟩, hpair_opp x y hx0 hy0 (Or.inl ⟨hxo, hye⟩)⟩
    · exact ⟨[y, z], by simp, ⟨[x], [], rfl⟩, hpair_opp y z hy0 hz0 (Or.inl ⟨hyo, hze⟩)⟩
    · have hadd_mem : ∀ u v : ZMod n, Odd u.val → Odd v.val → u.val + v.val < n → -(u + v) ∈ A :=
        fun u v huo hvo huv ↦ by
        have hval : (u + v).val = u.val + v.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt huv]
        have hu_pos : 0 < u.val := by rcases huo with ⟨a, ha⟩; omega
        have huv0 : u + v ≠ 0 := fun h ↦ by
          have h0 := congrArg ZMod.val h; rw [hval, ZMod.val_zero] at h0; omega
        exact odd_val_neg_of_odd_of_even hodd huv0 (hval ▸ huo.add_odd hvo)
      by_cases hxy : x.val + y.val < n
      · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
          (List.isWeightedZeroSum_triple.mpr
            ⟨z, hzo, z, hzo, -(x + y), hadd_mem x y hxo hyo hxy, by simp [smul_eq_mul]; ring⟩)
      · by_cases hyz : y.val + z.val < n
        · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
            (List.isWeightedZeroSum_triple.mpr
              ⟨-(y + z), hadd_mem y z hyo hzo hyz, x, hxo, x, hxo, by simp [smul_eq_mul]; ring⟩)
        · by_cases hxz : x.val + z.val < n
          · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
              (List.isWeightedZeroSum_triple.mpr
                ⟨y, hyo, -(x + z), hadd_mem x z hxo hzo hxz, y, hyo, by simp [smul_eq_mul]; ring⟩)
          · have hgt : ∀ u v : ZMod n, Odd u.val → Odd v.val → ¬ u.val + v.val < n →
                n < u.val + v.val := fun u v huo hvo _ ↦ by
              have : u.val + v.val ≠ n := fun h ↦
                (Nat.not_even_iff_odd.mpr hodd) (h ▸ huo.add_odd hvo)
              omega
            have hxy_gt := hgt x y hxo hyo hxy; have hyz_gt := hgt y z hyo hzo hyz
            have hxz_gt := hgt x z hxo hzo hxz
            have hneg : ∀ w : ZMod n, w ≠ 0 → (-w).val = n - w.val := fun w hw ↦ by
              rw [ZMod.neg_val]; simp [hw]
            have hnx := hneg x hx0; have hny := hneg y hy0; have hnz := hneg z hz0
            have hx_lt := ZMod.val_lt x; have hy_lt := ZMod.val_lt y; have hz_lt := ZMod.val_lt z
            have hih := ih _ (by omega) (-x) (-y) (-z) rfl
            have hmap : [-x, -y, -z].map (fun w ↦ ((-1 : (ZMod n)ˣ) : ZMod n) * w) = [x, y, z] :=
              by simp
            rw [← hmap]
            exact (List.hasWeightedConsecZeroSum_map_mul_unit_iff (-1 : (ZMod n)ˣ)).mpr hih

/-- For odd `n ≥ 3` and `A` the set of all odd elements of `ZMod n`, `D_A(n) = C_A(n) = 3`. -/
theorem weightedDavenport_and_consec_odd_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    let A : Set (ZMod n) := {x : ZMod n | Odd x.val}
    Module.weightedDavenport (ZMod n) (ZMod n) A = 3 ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = 3 := by
  intro A
  have : NeZero n := ⟨by omega⟩
  have h1_val : (1 : ZMod n).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (a := 1) (n := n) (by omega)
  have hA_ne : A.Nonempty := ⟨1, by change Odd (1 : ZMod n).val; rw [h1_val]; exact odd_one⟩
  have hlower : 3 ≤ Module.weightedDavenport (ZMod n) (ZMod n) A := by
    suffices 2 < Module.weightedDavenport (ZMod n) (ZMod n) A by omega
    rw [Module.lt_weightedDavenport_iff hA_ne]
    refine ⟨[1, 1], rfl, ?_⟩
    rw [hasWeightedZeroSumSubseq_pair_iff, List.hasWeightedConsecZeroSum_pair]
    rintro (⟨a, ha, h0⟩ | ⟨b, hb, h0⟩ | ⟨a, ha, b, hb, h0⟩)
    · simp only [smul_eq_mul, mul_one] at h0; simp [A, h0] at ha
    · simp only [smul_eq_mul, mul_one] at h0; simp [A, h0] at hb
    · simp only [smul_eq_mul, mul_one] at h0
      have hdvd : n ∣ a.val + b.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact h0
      have ha_lt := ZMod.val_lt a; have hb_lt := ZMod.val_lt b
      have hev : Even (a.val + b.val) := ha.add_odd hb
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩; rcases hodd with ⟨kn, hkn⟩; nlinarith
      subst hq1; rw [mul_one] at hq
      exact (Nat.not_even_iff_odd.mpr hodd) (hq ▸ hev)
  have hupper : Module.weightedConsecZeroSum (ZMod n) (ZMod n) A ≤ 3 := by
    rw [Module.weightedConsecZeroSum_le_iff hA_ne]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hS
    exact hasWeightedConsecZeroSum_triple_odd_of_odd hn hodd (x.val + y.val + z.val) x y z rfl
  have hDC := Module.weightedDavenport_le_weightedConsecZeroSum (ZMod n) (ZMod n) hA_ne
  exact ⟨by omega, by omega⟩

/-- For odd `n ≥ 3` and `A` the set of nonzero even elements of `ZMod n`,
`D_A(n) = C_A(n) = 3`. -/
theorem weightedDavenport_and_consec_nonzero_even_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    let A : Set (ZMod n) := {x : ZMod n | x ≠ 0 ∧ Even x.val}
    Module.weightedDavenport (ZMod n) (ZMod n) A = 3 ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A = 3 := by
  intro A
  set B : Set (ZMod n) := {x : ZMod n | Odd x.val}
  have his : ∀ T : List (ZMod n), T.IsWeightedZeroSum A ↔ T.IsWeightedZeroSum B := fun T ↦ by
    constructor
    · rintro ⟨a, ha, hsum⟩
      refine ⟨fun i ↦ -a i, fun i ↦ odd_val_neg_of_odd_of_even hodd (ha i).1 (ha i).2, ?_⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
    · rintro ⟨b, hb, hsum⟩
      refine ⟨fun i ↦ -b i, fun i ↦ ⟨fun h0 ↦ ?_, even_val_neg_of_odd_of_odd hodd (hb i)⟩, ?_⟩
      · have hbi := hb i; simp [B, neg_eq_zero.mp h0] at hbi
      · simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
  have hD_eq : Module.weightedDavenport (ZMod n) (ZMod n) A =
      Module.weightedDavenport (ZMod n) (ZMod n) B := by
    simp only [Module.weightedDavenport_def, List.hasWeightedZeroSumSubseq_iff, his]
  have hC_eq : Module.weightedConsecZeroSum (ZMod n) (ZMod n) A =
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) B := by
    simp only [Module.weightedConsecZeroSum_def, List.hasWeightedConsecZeroSum_iff, his]
  rw [hD_eq, hC_eq]
  exact weightedDavenport_and_consec_odd_of_odd hn hodd

end HalfOddRemark

/-! ### 4. `k`-th Powers of Units in Prime Fields and Subgroup Criteria -/

section UnitPowersAndFields

/-- Let `p` and `k` be odd primes such that `k ∣ p - 1` and `¬ k ^ 2 ∣ p - 1`. Then the
`U(p)^k`-weighted Davenport constant satisfies `D_{U(p)^k}(p) ≤ k`. -/
theorem weightedDavenport_unitPowSet_le_of_prime {p k : ℕ} (hp : p.Prime) (hk : k.Prime)
    (hp_odd : p ≠ 2) (hk_odd : k ≠ 2) (hdiv : k ∣ p - 1) (hndiv : ¬ k ^ 2 ∣ p - 1) :
    Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p k) ≤ k := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hcardU : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let H : Subgroup (ZMod p)ˣ := (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hH_idx : H.index = k := by
    rw [IsCyclic.index_powMonoidHom_range, hcardU]; exact Nat.gcd_eq_right hdiv
  have hcardQ : Fintype.card ((ZMod p)ˣ ⧸ H) = k := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  obtain ⟨m, hm⟩ := hdiv
  have hm_pos : 0 < m := by
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le hp_odd.symm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  let c : (ZMod p)ˣ := g ^ m
  have hc_ord : orderOf c = k := by
    rw [orderOf_pow g, hg_ord, hm, Nat.gcd_eq_right (dvd_mul_left m k),
      Nat.mul_div_cancel k hm_pos]
  have hc_ne1 : c ≠ 1 := fun h1 ↦ hk.ne_one (by rw [h1, orderOf_one] at hc_ord; exact hc_ord.symm)
  have hc_notMem : c ∉ H := by
    rintro ⟨a, ha⟩; simp only [powMonoidHom_apply] at ha
    have hord_dvd : orderOf a ∣ k ^ 2 := orderOf_dvd_of_pow_eq_one
      (by rw [sq, pow_mul, ha, ← hc_ord, pow_orderOf_eq_one])
    have hord_ndvd : ¬ orderOf a ∣ k := fun hdvd ↦
      hc_ne1 (ha ▸ orderOf_dvd_iff_pow_eq_one.mp hdvd)
    obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hk).mp hord_dvd
    have hi2 : i = 2 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact (hord_ndvd (by rw [hi_eq, pow_zero]; exact one_dvd k)).elim
      · exact (hord_ndvd (by rw [hi_eq, pow_one])).elim
      · rfl
    exact hndiv (by rw [← hcardU, ← hi2, ← hi_eq]; exact orderOf_dvd_natCard a)
  let q : (ZMod p)ˣ →* (ZMod p)ˣ ⧸ H := QuotientGroup.mk' H
  have hqc_ne1 : q c ≠ 1 := fun h1 ↦ hc_notMem ((QuotientGroup.eq_one_iff c).mp h1)
  have hqc_ord : orderOf (q c) = k := by
    have hpow : (q c) ^ k = 1 := by rw [← map_pow, ← hc_ord, pow_orderOf_eq_one, map_one]
    rcases hk.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hk'
    · exact (hqc_ne1 (orderOf_eq_one_iff.mp h1)).elim
    · exact hk'
  let φ : Fin k → (ZMod p)ˣ ⧸ H := fun l ↦ (q c) ^ l.1
  have hφ_inj : Function.Injective φ := fun l₁ l₂ h ↦ by
    have hmod := pow_eq_pow_iff_modEq.mp h
    rw [Nat.ModEq, hqc_ord, Nat.mod_eq_of_lt l₁.2, Nat.mod_eq_of_lt l₂.2] at hmod
    exact Fin.ext hmod
  let eφ : Fin k ≃ (ZMod p)ˣ ⧸ H := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hcardQ]⟩)
  rw [Module.weightedDavenport_le_iff (ZMod.unitPowSet_nonempty p k)]
  refine ⟨hk.pos, fun S hS ↦ ?_⟩
  by_cases h0 : (0 : ZMod p) ∈ S
  · exact List.hasWeightedZeroSumSubseq_of_zero_mem (ZMod.unitPowSet_nonempty p k) h0
  · have hunit : ∀ i : Fin S.length, IsUnit S[i] := fun i ↦
      isUnit_iff_ne_zero.mpr fun hi0 ↦ h0 (hi0 ▸ List.getElem_mem i.2)
    let u : Fin S.length → (ZMod p)ˣ := fun i ↦ (hunit i).unit
    have hu_val : ∀ i : Fin S.length, (u i : ZMod p) = S[i] := fun i ↦ (hunit i).unit_spec
    let g : Fin S.length → (ZMod p)ˣ ⧸ H := fun i ↦ q (u i)
    by_cases hginj : Function.Injective g
    · let eg : Fin S.length ≃ Fin k := (Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hginj, by rw [Fintype.card_fin, hS, hcardQ]⟩)).trans eφ.symm
      have heg : ∀ i : Fin S.length, q (u i) = q (c ^ (eg i).1) := fun i ↦ by
        rw [map_pow]; exact (eφ.apply_symm_apply (g i)).symm
      refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum
        (List.length_pos_iff.mp (hS ▸ hk.pos))
        ⟨fun i ↦ (((u i)⁻¹ * c ^ (eg i).1 : (ZMod p)ˣ) : ZMod p),
          fun i ↦ ZMod.coe_mem_unitPowSet_iff.mpr (QuotientGroup.eq.mp (heg i)), ?_⟩
      have hterm : ∀ i : Fin S.length,
          (((u i)⁻¹ * c ^ (eg i).1 : (ZMod p)ˣ) : ZMod p) • S[i] = (c : ZMod p) ^ (eg i).1 := by
        intro i; rw [smul_eq_mul, ← hu_val i, Units.val_mul, Units.val_pow_eq_pow_val]
        calc
          ((u i)⁻¹ : (ZMod p)ˣ) * (c : ZMod p) ^ (eg i).1 * (u i : ZMod p)
              = (((u i)⁻¹ : (ZMod p)ˣ) * (u i : ZMod p)) * (c : ZMod p) ^ (eg i).1 := by ring
          _ = (c : ZMod p) ^ (eg i).1 := by rw [Units.inv_mul, one_mul]
      simp_rw [hterm]
      rw [Fintype.sum_equiv eg _ (fun l : Fin k ↦ (c : ZMod p) ^ l.1) fun _ ↦ rfl,
        Fin.sum_univ_eq_sum_range]
      have hgeom : (∑ l ∈ Finset.range k, (c : ZMod p) ^ l) * ((c : ZMod p) - 1) = 0 := by
        rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, ← hc_ord, pow_orderOf_eq_one,
          Units.val_one, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr fun h ↦ hc_ne1 (Units.ext h))
    · unfold Function.Injective at hginj; push Not at hginj
      obtain ⟨i₁, i₂, hgi, hne⟩ := hginj
      obtain ⟨i, j, hij, hqij⟩ : ∃ i j : Fin S.length, i.1 < j.1 ∧ q (u i) = q (u j) := by
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
        · exact ⟨i₁, i₂, hlt, hgi⟩
        · exact (hne (Fin.ext heq)).elim
        · exact ⟨i₂, i₁, hgt, hgi.symm⟩
      let l : Fin k := eφ.symm (q (u i))
      have hqi : q (u i) = q (c ^ l.1) := by
        rw [map_pow]; exact (eφ.apply_symm_apply (q (u i))).symm
      have hqj : q (u j) = q (c ^ l.1) := hqij.symm.trans hqi
      let a : (ZMod p)ˣ := u i * (c ^ l.1)⁻¹; let b : (ZMod p)ˣ := u j * (c ^ l.1)⁻¹
      have haH : a ∈ H := by have h := QuotientGroup.eq.mp hqi.symm; rwa [mul_comm] at h
      have hbH : b ∈ H := by have h := QuotientGroup.eq.mp hqj.symm; rwa [mul_comm] at h
      have hnb_mem : -(b : ZMod p) ∈ ZMod.unitPowSet p k := by
        have hneg1 := ZMod.neg_one_mem_unitPowSet_of_odd (n := p) (hk.odd_of_ne_two hk_odd)
        have h := ZMod.mul_mem_unitPowSet hneg1 (ZMod.coe_mem_unitPowSet_iff.mpr hbH)
        rwa [neg_one_mul] at h
      refine ⟨[S[i], S[j]], by simp, sublist_pair_of_lt S hij j.2, List.isWeightedZeroSum_pair.mpr
        ⟨-(b : ZMod p), hnb_mem, (a : ZMod p), ZMod.coe_mem_unitPowSet_iff.mpr haH, ?_⟩⟩
      have hui : (u i : ZMod p) = (a : ZMod p) * ((c ^ l.1 : (ZMod p)ˣ) : ZMod p) := by simp [a]
      have huj : (u j : ZMod p) = (b : ZMod p) * ((c ^ l.1 : (ZMod p)ˣ) : ZMod p) := by simp [b]
      rw [smul_eq_mul, smul_eq_mul, ← hu_val i, ← hu_val j, hui, huj]; ring

/-- Sharpness of the odd-exponent hypothesis `k ≠ 2` for `k`-th power weights: at `p = 3, k = 2`,
`2 ∣ 3 - 1` and `¬ 2 ^ 2 ∣ 3 - 1`, yet `D_{U(3)^2}(3) = 3 > 2`. -/
theorem weightedDavenport_unitPowSet_two_three_gt_two :
    2 ∣ 3 - 1 ∧ ¬ 2 ^ 2 ∣ 3 - 1 ∧
      Module.weightedDavenport (ZMod 3) (ZMod 3) (ZMod.unitPowSet 3 2) = 3 ∧
      2 < Module.weightedDavenport (ZMod 3) (ZMod 3) (ZMod.unitPowSet 3 2) := by
  have hU3 : ZMod.unitPowSet 3 2 = {(1 : ZMod 3)} := by
    ext x; simp only [ZMod.mem_unitPowSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨1, by simpa using h.symm⟩⟩
    have hlt := ZMod.val_lt (u : ZMod 3)
    have hne0 : (u : ZMod 3).val ≠ 0 := fun h ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h)
    have hval : (u : ZMod 3).val = 1 ∨ (u : ZMod 3).val = 2 := by omega
    rw [← hu, ← ZMod.natCast_zmod_val (u : ZMod 3)]
    rcases hval with h | h <;> rw [h] <;> decide
  have hD : Module.weightedDavenport (ZMod 3) (ZMod 3) (ZMod.unitPowSet 3 2) = 3 := by
    rw [hU3]
    apply le_antisymm
    · exact (Module.weightedDavenport_le_card (ZMod 3) (ZMod 3)
        (Set.singleton_nonempty 1)).trans_eq (Nat.card_zmod 3)
    · suffices 2 < Module.weightedDavenport (ZMod 3) (ZMod 3) {(1 : ZMod 3)} by omega
      rw [Module.lt_weightedDavenport_iff (Set.singleton_nonempty 1)]
      refine ⟨[1, 1], rfl, ?_⟩
      rw [hasWeightedZeroSumSubseq_pair_iff, List.hasWeightedConsecZeroSum_pair]
      rintro (⟨a, ha, h0⟩ | ⟨b, hb, h0⟩ | ⟨a, ha, b, hb, h0⟩)
      · rw [Set.mem_singleton_iff.mp ha] at h0; revert h0; decide
      · rw [Set.mem_singleton_iff.mp hb] at h0; revert h0; decide
      · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at h0; revert h0; decide
  exact ⟨by decide, by decide, hD, by omega⟩

/-- For a field `F`, a subgroup `A ≤ Fˣ`, and units `x, y ∈ Fˣ`, the pair `[x, y]` has no
`A`-weighted zero-sum subsequence if and only if `x` and `-y` lie in different cosets of `A` in
`Fˣ`. -/
theorem not_hasWeightedZeroSumSubseq_pair_units_iff {F : Type*} [Field F] (A : Subgroup Fˣ)
    (x y : Fˣ) :
    ¬ ([(x : F), (y : F)] : List F).HasWeightedZeroSumSubseq (Units.val '' (A : Set Fˣ)) ↔
      (x : Fˣ ⧸ A) ≠ ((-y : Fˣ) : Fˣ ⧸ A) := by
  rw [hasWeightedZeroSumSubseq_pair_iff, List.hasWeightedConsecZeroSum_pair, not_iff_not]
  constructor
  · rintro (⟨_, ⟨_, _, rfl⟩, h0⟩ | ⟨_, ⟨_, _, rfl⟩, h0⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h0⟩)
    · simp [smul_eq_mul] at h0
    · simp [smul_eq_mul] at h0
    · rw [smul_eq_mul, smul_eq_mul, add_eq_zero_iff_eq_neg] at h0
      have hux : u * x = v * (-y) := Units.ext (by simpa [Units.val_neg, mul_neg] using h0)
      rw [QuotientGroup.eq]
      have hmem : x⁻¹ * (-y) = v⁻¹ * u := by
        rw [inv_mul_eq_iff_eq_mul, mul_left_comm, mul_comm x u, hux, inv_mul_cancel_left]
      exact hmem ▸ A.mul_mem (A.inv_mem hv) hu
  · intro hq; rw [QuotientGroup.eq] at hq
    refine Or.inr (Or.inr
      ⟨((x⁻¹ * (-y) : Fˣ) : F), ⟨x⁻¹ * (-y), hq, rfl⟩, (1 : F), ⟨1, A.one_mem, rfl⟩, ?_⟩)
    have hmul : ((x⁻¹ * (-y) : Fˣ) : F) * (x : F) = -(y : F) := by
      rw [Units.val_mul, Units.val_neg]
      calc
        ((x⁻¹ : Fˣ) : F) * -(y : F) * (x : F)
            = -((((x⁻¹ : Fˣ) : F) * (x : F)) * (y : F)) := by ring
        _ = -(y : F) := by rw [Units.inv_mul, one_mul]
    rw [smul_eq_mul, smul_eq_mul, hmul, one_mul, neg_add_cancel]

/-- For a field `F`, a subgroup `A ≤ Fˣ`, and elements `x, y ∈ F`, the pair `[x, y]` has no
`A`-weighted zero-sum subsequence if and only if `x` and `y` are units with `x` and `-y` in
different cosets of `A` in `Fˣ`. -/
theorem not_hasWeightedZeroSumSubseq_pair_field_iff {F : Type*} [Field F] (A : Subgroup Fˣ)
    (x y : F) :
    ¬ ([x, y] : List F).HasWeightedZeroSumSubseq (Units.val '' (A : Set Fˣ)) ↔
      ∃ (hx : IsUnit x) (hy : IsUnit y), (hx.unit : Fˣ ⧸ A) ≠ ((-hy.unit : Fˣ) : Fˣ ⧸ A) := by
  have hW_ne : (Units.val '' (A : Set Fˣ)).Nonempty := ⟨1, 1, A.one_mem, rfl⟩
  constructor
  · intro hno
    have hx : IsUnit x := isUnit_iff_ne_zero.mpr fun h ↦
      hno (List.hasWeightedZeroSumSubseq_of_zero_mem hW_ne (by simp [h]))
    have hy : IsUnit y := isUnit_iff_ne_zero.mpr fun h ↦
      hno (List.hasWeightedZeroSumSubseq_of_zero_mem hW_ne (by simp [h]))
    refine ⟨hx, hy, (not_hasWeightedZeroSumSubseq_pair_units_iff A hx.unit hy.unit).mp ?_⟩
    simpa [hx.unit_spec, hy.unit_spec] using hno
  · rintro ⟨hx, hy, hne⟩
    simpa [hx.unit_spec, hy.unit_spec] using
      (not_hasWeightedZeroSumSubseq_pair_units_iff A hx.unit hy.unit).mpr hne

/-- For a finite field `F` and a proper subgroup `A < ⊤` of `Fˣ`, the `A`-weighted Davenport
constant satisfies `D_A(F) ≥ 3`. -/
theorem three_le_weightedDavenport_field_of_lt_top {F : Type*} [Field F] [Finite F]
    (A : Subgroup Fˣ) (hA : A < ⊤) :
    3 ≤ Module.weightedDavenport F F (Units.val '' (A : Set Fˣ)) := by
  have hW_ne : (Units.val '' (A : Set Fˣ)).Nonempty := ⟨1, 1, A.one_mem, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, u ∉ A := by
    by_contra hall; push Not at hall; exact hA.ne (eq_top_iff.mpr fun u _ ↦ hall u)
  have hcoset : (u : Fˣ ⧸ A) ≠ ((-(-1 : Fˣ) : Fˣ) : Fˣ ⧸ A) := by
    rw [neg_neg]; exact fun h1 ↦ hu ((QuotientGroup.eq_one_iff u).mp h1)
  have hlt : 2 < Module.weightedDavenport F F (Units.val '' (A : Set Fˣ)) :=
    (Module.lt_weightedDavenport_iff hW_ne).mpr ⟨[(u : F), ((-1 : Fˣ) : F)], rfl,
      (not_hasWeightedZeroSumSubseq_pair_units_iff A u (-1)).mpr hcoset⟩
  omega

/-- For a prime `p` and an integer `k ≥ 2` dividing `p - 1`, `D_{U(p)^k}(p) ≥ 3`. -/
theorem three_le_weightedDavenport_unitPowSet_prime {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hdiv : k ∣ p - 1) :
    3 ≤ Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p k) := by
  have : Fact p.Prime := ⟨hp⟩
  let H : Subgroup (ZMod p)ˣ := (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hidx : H.index = k := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
    exact Nat.gcd_eq_right hdiv
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h1 : H.index = 1 := Subgroup.index_eq_one.mpr htop; omega
  have hset : Units.val '' (H : Set (ZMod p)ˣ) = ZMod.unitPowSet p k := by
    ext a
    simp only [Set.mem_image, SetLike.mem_coe, H, MonoidHom.mem_range, powMonoidHom_apply,
      ZMod.mem_unitPowSet_iff]
    exact ⟨fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ⟨v, h⟩, fun ⟨v, h⟩ ↦ ⟨v ^ k, ⟨v, rfl⟩, h⟩⟩
  rw [← hset]
  exact three_le_weightedDavenport_field_of_lt_top H hH_lt

end UnitPowersAndFields

end Papers.arxiv_2203_02665

end
