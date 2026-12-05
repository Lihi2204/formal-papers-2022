module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.RowSupportAux

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Known Small-Parameter Values for $K_5 \square K_q$ in `arXiv:2207.01023`

Exact formula for $\mathrm{achr}(K_5 \square K_q)$ when $q \ge 43$ from Mirko Horňák, *"On the
achromatic number of the Cartesian product of two complete graphs"* (`arXiv:2207.01023`), proved on
canonical `SimpleGraph` and `Finset` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.theorem_known_part4`: for `43 ≤ q`,
  `achrCompleteProd 5 q = (9 * q) / 5`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1 (`\label{known}`, `main.tex:61-68`), Part 4: `theorem_known_part4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Lower Bound for $K_5 \square K_q$ ($q \ge 43$) -/

private def arrToMatrix {q c : ℕ} (hc : 0 < c) (rows : Array (Array ℕ)) :
    Fin 5 → Fin q → Fin c :=
  fun i j ↦ ⟨((rows.getD i.1 #[]).getD j.1 0) % c, Nat.mod_lt _ hc⟩

private def blockB5 : Fin 5 → Fin 5 → Fin 9 := arrToMatrix (by omega) #[
  #[0,1,2,3,4], #[5,0,6,7,8], #[1,5,7,8,6], #[2,3,4,6,5], #[3,2,8,4,7]]

private def blockM15 : Fin 5 → Fin 15 → Fin 27 := arrToMatrix (by omega) #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14], #[1,0,15,2,16,17,18,19,20,21,22,23,24,25,26],
  #[3,4,5,15,17,16,19,18,21,20,23,22,25,26,24], #[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
  #[7,6,9,8,11,10,13,12,22,14,21,24,26,23,25]]

private def blockM16 : Fin 5 → Fin 16 → Fin 28 := arrToMatrix (by omega) #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27], #[12,13,14,15,16,17,18,19,20,21,22,23,25,24,27,26],
  #[1,0,3,2,12,13,14,15,16,17,18,19,20,21,22,23], #[4,5,6,7,8,9,10,11,12,13,14,15,26,27,24,25],
  #[5,4,7,6,9,8,11,10,17,16,19,18,21,20,23,22]]

private def blockM17 : Fin 5 → Fin 17 → Fin 30 := arrToMatrix (by omega) #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,27,28,29], #[14,0,15,16,17,18,19,20,21,22,23,24,25,26,28,29,27],
  #[1,2,3,4,14,15,16,17,18,19,20,21,22,23,24,25,26],
  #[5,6,7,8,9,10,11,12,13,14,15,16,17,18,29,27,28],
  #[6,5,8,7,10,9,12,11,19,13,21,20,23,22,25,26,24]]

private def blockM18 : Fin 5 → Fin 18 → Fin 32 := arrToMatrix (by omega) #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,30,31],
  #[1,0,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,30],
  #[2,3,4,5,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
  #[6,7,8,9,10,11,12,13,14,15,16,17,18,19,30,31,20,21],
  #[7,6,9,8,11,10,13,12,15,14,23,22,25,24,27,26,29,28]]

private def blockM19 : Fin 5 → Fin 19 → Fin 34 := arrToMatrix (by omega) #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,33],
  #[1,0,18,2,19,20,21,22,23,24,25,26,27,28,29,30,31,33,32],
  #[3,4,5,6,18,19,20,21,22,23,24,25,26,27,28,29,30,32,31],
  #[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,33,23,24],
  #[8,7,10,9,12,11,14,13,16,15,26,17,25,29,27,28,32,31,30]]

private def inF5Mask (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (b0 && b1 && !b2 && !b3 && !b4) || (b0 && !b1 && b2 && !b3 && !b4) ||
  (b0 && !b1 && !b2 && b3 && b4) || (!b0 && b1 && b2 && b3 && !b4) ||
  (!b0 && b1 && b2 && !b3 && b4) || (b0 && b1 && !b2 && b3 && !b4)

private lemma inF5Mask_inter :
    ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
      inF5Mask a0 a1 a2 a3 a4 = true → inF5Mask b0 b1 b2 b3 b4 = true →
      ((a0 && b0) || (a1 && b1) || (a2 && b2) || (a3 && b3) || (a4 && b4)) = true := by decide

private def rowHas {β γ : Type*} [Fintype β] [DecidableEq γ]
    (M : Fin 5 → β → γ) (i : Fin 5) (c : γ) : Bool :=
  decide (∃ j : β, M i j = c)

private def hasSupportInF5 {β γ : Type*} [Fintype β] [DecidableEq γ]
    (M : Fin 5 → β → γ) : Prop :=
  ∀ c : γ, inF5Mask (rowHas M 0 c) (rowHas M 1 c) (rowHas M 2 c) (rowHas M 3 c)
    (rowHas M 4 c) = true

private lemma blockB5_proper : SimpleGraph.IsProperBoxMatrix blockB5 := ⟨by decide, by decide⟩
private lemma blockB5_f5 : hasSupportInF5 blockB5 := by intro c; revert c; decide
private lemma blockM15_proper : SimpleGraph.IsProperBoxMatrix blockM15 := ⟨by decide, by decide⟩
private lemma blockM15_f5 : hasSupportInF5 blockM15 := by intro c; revert c; decide
private lemma blockM16_proper : SimpleGraph.IsProperBoxMatrix blockM16 := ⟨by decide, by decide⟩
private lemma blockM16_f5 : hasSupportInF5 blockM16 := by intro c; revert c; decide
private lemma blockM17_proper : SimpleGraph.IsProperBoxMatrix blockM17 := ⟨by decide, by decide⟩
private lemma blockM17_f5 : hasSupportInF5 blockM17 := by intro c; revert c; decide
private lemma blockM18_proper : SimpleGraph.IsProperBoxMatrix blockM18 := ⟨by decide, by decide⟩
private lemma blockM18_f5 : hasSupportInF5 blockM18 := by intro c; revert c; decide
private lemma blockM19_proper : SimpleGraph.IsProperBoxMatrix blockM19 := ⟨by decide, by decide⟩
private lemma blockM19_f5 : hasSupportInF5 blockM19 := by intro c; revert c; decide

private lemma lower_combine_bound {q₀ c₀ : ℕ} (hq₀ : 1 ≤ q₀) {M₀ : Fin 5 → Fin q₀ → Fin c₀}
    (hM₀_prop : SimpleGraph.IsProperBoxMatrix M₀) (hM₀_f5 : hasSupportInF5 M₀) (m : ℕ) :
    9 * m + c₀ ≤ achrCompleteProd 5 (5 * m + q₀) := by
  let M : Fin 5 → (Fin m × Fin 5) ⊕ Fin q₀ → (Fin m × Fin 9) ⊕ Fin c₀ :=
    fun i ↦ Sum.elim (fun p ↦ Sum.inl (p.1, blockB5 i p.2)) (fun j ↦ Sum.inr (M₀ i j))
  have hprop : SimpleGraph.IsProperBoxMatrix M := isProperBoxMatrix_sumElim
    (⟨fun i _ _ h ↦ let h' := Prod.mk.inj (Sum.inl.inj h); Prod.ext h'.1 (blockB5_proper.1 i h'.2),
      fun ⟨_, j⟩ _ _ h ↦ blockB5_proper.2 j (Prod.mk.inj (Sum.inl.inj h)).2⟩ :
      SimpleGraph.IsProperBoxMatrix (fun i (p : Fin m × Fin 5) ↦ Sum.inl (p.1, blockB5 i p.2)))
    (⟨fun i _ _ h ↦ hM₀_prop.1 i (Sum.inr.inj h), fun j _ _ h ↦ hM₀_prop.2 j (Sum.inr.inj h)⟩ :
      SimpleGraph.IsProperBoxMatrix (fun i (j : Fin q₀) ↦ Sum.inr (M₀ i j)))
    fun _ _ _ _ h ↦ by cases h
  have hsupp_in_f5 : ∀ z : (Fin m × Fin 9) ⊕ Fin c₀,
      inF5Mask (decide (∃ x, M 0 x = z)) (decide (∃ x, M 1 x = z))
        (decide (∃ x, M 2 x = z)) (decide (∃ x, M 3 x = z))
        (decide (∃ x, M 4 x = z)) = true := by
    rintro (⟨k, c⟩ | c)
    · have heq (i : Fin 5) :
          decide (∃ x : (Fin m × Fin 5) ⊕ Fin q₀, M i x = Sum.inl (k, c)) =
            rowHas blockB5 i c :=
        decide_eq_decide.mpr
          ⟨fun ⟨x, hx⟩ ↦ by rcases x with ⟨_, j⟩ | _ <;>
              [exact ⟨j, (Prod.mk.inj (Sum.inl.inj hx)).2⟩; cases hx],
           fun ⟨j, h⟩ ↦ ⟨Sum.inl (k, j), congrArg Sum.inl (Prod.ext rfl h)⟩⟩
      rw [heq 0, heq 1, heq 2, heq 3, heq 4]; exact blockB5_f5 c
    · have heq (i : Fin 5) :
          decide (∃ x : (Fin m × Fin 5) ⊕ Fin q₀, M i x = Sum.inr c) = rowHas M₀ i c :=
        decide_eq_decide.mpr
          ⟨fun ⟨x, hx⟩ ↦ by rcases x with ⟨_, _⟩ | j <;> [cases hx; exact ⟨j, Sum.inr.inj hx⟩],
           fun ⟨j, h⟩ ↦ ⟨Sum.inr j, congrArg Sum.inr h⟩⟩
      rw [heq 0, heq 1, heq 2, heq 3, heq 4]; exact hM₀_f5 c
  have hcomp : SimpleGraph.IsCompleteBoxMatrix M := by
    have : Nonempty (Fin 5) := ⟨0⟩
    have : Nonempty ((Fin m × Fin 5) ⊕ Fin q₀) := ⟨Sum.inr ⟨0, hq₀⟩⟩
    rw [SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty]
    refine ⟨hprop, fun z₁ z₂ _ ↦ ?_⟩
    have hinter := inF5Mask_inter _ _ _ _ _ _ _ _ _ _ (hsupp_in_f5 z₁) (hsupp_in_f5 z₂)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hinter
    rcases hinter with (((⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ | ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩) |
        ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩) | ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩) | ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ <;>
      exact Or.inl ⟨_, x₁, x₂, h₁, h₂⟩
  have hle := le_achrCompleteProd_of_isCompleteBoxMatrix hcomp
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
  simpa [mul_comm] using hle

private theorem theorem_known_part4_lower {q : ℕ} (hq : 43 ≤ q) :
    (9 * q) / 5 ≤ achrCompleteProd 5 q := by
  set m := q / 5 - 3; have hdiv : 5 * (q / 5) + q % 5 = q := Nat.div_add_mod q 5
  have hmod : q % 5 < 5 := Nat.mod_lt q (by omega); set r := q % 5; interval_cases r
  · rw [show (9 * q) / 5 = 9 * m + 27 by omega, show q = 5 * m + 15 by omega]
    exact lower_combine_bound (by omega) blockM15_proper blockM15_f5 m
  · rw [show (9 * q) / 5 = 9 * m + 28 by omega, show q = 5 * m + 16 by omega]
    exact lower_combine_bound (by omega) blockM16_proper blockM16_f5 m
  · rw [show (9 * q) / 5 = 9 * m + 30 by omega, show q = 5 * m + 17 by omega]
    exact lower_combine_bound (by omega) blockM17_proper blockM17_f5 m
  · rw [show (9 * q) / 5 = 9 * m + 32 by omega, show q = 5 * m + 18 by omega]
    exact lower_combine_bound (by omega) blockM18_proper blockM18_f5 m
  · rw [show (9 * q) / 5 = 9 * m + 34 by omega, show q = 5 * m + 19 by omega]
    exact lower_combine_bound (by omega) blockM19_proper blockM19_f5 m

/-! ### 2. Upper Bound Tools and Orbit Contradiction Lemma -/

private def pairs5 : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun e : Finset (Fin 5) ↦ e.card = 2

private def compCount {q a : ℕ} (M : Fin 5 → Fin q → Fin a) (e : Finset (Fin 5)) : ℕ :=
  ∑ S ∈ (Finset.univ \ e).powerset, supportCount M S

private def edgeSet {q a : ℕ} (M : Fin 5 → Fin q → Fin a) : Finset (Finset (Fin 5)) :=
  pairs5.filter fun e ↦ 0 < supportCount M e

private def zeroCompSet {q a : ℕ} (M : Fin 5 → Fin q → Fin a) : Finset (Finset (Fin 5)) :=
  (edgeSet M).filter fun e ↦ compCount M e = 0

private lemma card_two_of_mem_edgeSet {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    {e : Finset (Fin 5)} (he : e ∈ edgeSet M) : e.card = 2 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2

private lemma compCount_le_six_of_mem_edgeSet {q a : ℕ} (hq : 1 ≤ q) {M : Fin 5 → Fin q → Fin a}
    (hM : M ∈ MatClass 5 q Finset.univ) {e : Finset (Fin 5)} (he : e ∈ edgeSet M) :
    compCount M e ≤ 6 := by
  have he2 : e.card = 2 := card_two_of_mem_edgeSet he
  have hle := sum_supportCount_subset_le (p := 5) (q := q) (B := Finset.univ \ e) (by omega) hq hM
    disjoint_sdiff_self_right (Finset.mem_filter.mp he).2
  have hcard : (Finset.univ \ e).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ e),
      Finset.card_univ, Fintype.card_fin, he2]
  rw [he2, hcard] at hle; exact le_trans hle (by decide)

private lemma supportCount_le_six_of_compCount_pos {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    {e : Finset (Fin 5)} (he : e ∈ edgeSet M) (hcomp : 0 < compCount M e) :
    supportCount M e ≤ 6 := by
  have he2 : e.card = 2 := card_two_of_mem_edgeSet he
  obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hcomp)
  have hS_sub : S ⊆ Finset.univ \ e := Finset.mem_powerset.mp hS_mem
  have hS_card_le : S.card ≤ 3 := by
    have := Finset.card_le_card hS_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ e),
      Finset.card_univ, Fintype.card_fin, he2] at this; exact this
  have hle := sum_supportCount_subset_le (p := 5) (q := q) (by omega) hq hM
    (Finset.disjoint_of_subset_left hS_sub disjoint_sdiff_self_left) (Nat.pos_of_ne_zero hS_ne)
  have hsingle : supportCount M e ≤ ∑ T ∈ e.powerset, supportCount M T :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_powerset.mpr Finset.Subset.rfl)
  rw [he2] at hle; have hmul : S.card * 2 ≤ 6 := Nat.mul_le_mul_right 2 hS_card_le; omega

private lemma supportCount_le_four_of_disjoint {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    {e f : Finset (Fin 5)} (he : e ∈ edgeSet M) (hf : f ∈ edgeSet M) (hdisj : Disjoint e f) :
    supportCount M e ≤ 4 := by
  have hle := sum_supportCount_subset_le (p := 5) (q := q) (by omega) hq hM hdisj.symm
    (Finset.mem_filter.mp hf).2
  have hsingle : supportCount M e ≤ ∑ T ∈ e.powerset, supportCount M T :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_powerset.mpr Finset.Subset.rfl)
  rw [card_two_of_mem_edgeSet he, card_two_of_mem_edgeSet hf] at hle; omega

private lemma not_disjoint_of_mem_zeroCompSet {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    {e S : Finset (Fin 5)} (he : e ∈ zeroCompSet M) (hS : 0 < supportCount M S) :
    ¬ Disjoint S e := fun hdisj ↦ by
  have hcomp0 : compCount M e = 0 := (Finset.mem_filter.mp he).2
  have hsub : S ∈ (Finset.univ \ e).powerset := Finset.mem_powerset.mpr fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxe ↦ Finset.disjoint_left.mp hdisj hx hxe⟩
  have hle := Finset.single_le_sum (f := supportCount M) (fun _ _ ↦ Nat.zero_le _) hsub
  change supportCount M S ≤ compCount M e at hle; omega

private lemma card_ge_two_of_supportCount_pos {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    {S : Finset (Fin 5)} (hS : 0 < supportCount M S) : 2 ≤ S.card := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, hempty] at hS; omega
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; rw [hsing i] at hS; omega

private lemma sum_pairs5_ite_mem {f : Finset (Fin 5) → ℕ} {S : Finset (Finset (Fin 5))}
    (hS : S ⊆ pairs5) : (∑ e ∈ pairs5, (if e ∈ S then 1 else 0) * f e) = ∑ e ∈ S, f e := by
  have h1 : ∀ e ∈ pairs5, (if e ∈ S then 1 else 0) * f e = if e ∈ S then f e else 0 := by
    intro e _; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hS]

private lemma weighted_bound_5 {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (hM : M ∈ MatClass 5 q Finset.univ) (den : ℕ) (w : Fin 5 → ℕ) (cw xw : Finset (Fin 5) → ℕ)
    (hcoeff : ∀ S : Finset (Fin 5), 0 < supportCount M S →
      den ≤ (∑ i ∈ S, w i) + (∑ e ∈ pairs5, if Disjoint S e then cw e else 0) +
        (if S.card = 2 then xw S else 0)) :
    den * a ≤ (∑ i : Fin 5, w i) * q +
      (∑ e ∈ pairs5, cw e * compCount M e) + (∑ e ∈ pairs5, xw e * supportCount M e) := by
  have hsum_a : den * a = ∑ S : Finset (Fin 5), den * supportCount M S :=
    (congrArg (den * ·) (sum_supportCount_eq M).symm).trans (Finset.mul_sum _ _ _)
  have hsum_le : ∑ S : Finset (Fin 5), den * supportCount M S ≤
      ∑ S : Finset (Fin 5), ((∑ i ∈ S, w i) +
        (∑ e ∈ pairs5, if Disjoint S e then cw e else 0) +
        (if S.card = 2 then xw S else 0)) * supportCount M S :=
    Finset.sum_le_sum fun S _ ↦ by
      rcases Nat.eq_zero_or_pos (supportCount M S) with h0 | hpos
      · simp [h0]
      · exact Nat.mul_le_mul_right _ (hcoeff S hpos)
  have hsplit : ∑ S : Finset (Fin 5),
        ((∑ i ∈ S, w i) + (∑ e ∈ pairs5, if Disjoint S e then cw e else 0) +
          (if S.card = 2 then xw S else 0)) * supportCount M S =
      (∑ S : Finset (Fin 5), (∑ i ∈ S, w i) * supportCount M S) +
      (∑ S : Finset (Fin 5), (∑ e ∈ pairs5, if Disjoint S e then cw e else 0) * supportCount M S) +
      (∑ S : Finset (Fin 5), (if S.card = 2 then xw S else 0) * supportCount M S) := by
    simp only [add_mul, Finset.sum_add_distrib]
  have hterm1 : ∑ S : Finset (Fin 5), (∑ i ∈ S, w i) * supportCount M S =
      (∑ i : Fin 5, w i) * q := by
    have h1 (S : Finset (Fin 5)) : (∑ i ∈ S, w i) * supportCount M S =
        ∑ i : Fin 5, if i ∈ S then w i * supportCount M S else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_supportCount_mem_eq hM i]
  have hterm2 : ∑ S : Finset (Fin 5),
        (∑ e ∈ pairs5, if Disjoint S e then cw e else 0) * supportCount M S =
      ∑ e ∈ pairs5, cw e * compCount M e := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfilt (S : Finset (Fin 5)) : (if Disjoint S e then cw e else 0) * supportCount M S =
        if S ∈ (Finset.univ \ e).powerset then cw e * supportCount M S else 0 := by
      have heq : Disjoint S e ↔ S ∈ (Finset.univ \ e).powerset := by
        rw [Finset.mem_powerset, Finset.subset_sdiff, and_iff_right (Finset.subset_univ S)]
      split_ifs with h1 h2 h2 <;>
        first | rfl | exact False.elim (h2 (heq.mp h1)) | exact False.elim (h1 (heq.mpr h2)) | simp
    simp_rw [hfilt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, compCount,
      ← Finset.mul_sum]
  have hterm3 : ∑ S : Finset (Fin 5), (if S.card = 2 then xw S else 0) * supportCount M S =
      ∑ e ∈ pairs5, xw e * supportCount M e := by
    have hfilt (S : Finset (Fin 5)) : (if S.card = 2 then xw S else 0) * supportCount M S =
        if S ∈ pairs5 then xw S * supportCount M S else 0 := by
      simp only [pairs5, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp
    simp_rw [hfilt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  linarith

private lemma upper_arith {q a den sw const : ℕ} (hq : 43 ≤ q)
    (ha : (9 * q) / 5 + 1 ≤ a) (hle : den * a ≤ sw * q + const)
    (h43 : sw * 43 + const < den * 78) (h44 : sw * 44 + const < den * 80)
    (h45 : 5 * sw ≤ 9 * den ∧ 5 * (sw * 45 + const) < den * (9 * 45 + 1)) : False := by
  by_cases h43q : q = 43
  · subst h43q; have : den * 78 ≤ den * a := Nat.mul_le_mul_left den (by omega); omega
  · by_cases h44q : q = 44
    · subst h44q; have : den * 80 ≤ den * a := Nat.mul_le_mul_left den (by omega); omega
    · have hq45 : 45 ≤ q := by omega
      have hdiv := Nat.div_add_mod (9 * q) 5
      have hmod := Nat.mod_lt (9 * q) (by decide : 0 < 5)
      have h5a : 9 * q + 1 ≤ 5 * a := by omega
      have hmul1 : den * (9 * q + 1) ≤ 5 * (den * a) := by nlinarith
      have hstep : 5 * sw * (q - 45) ≤ 9 * den * (q - 45) := Nat.mul_le_mul_right _ h45.1
      have hbase := h45.2; nlinarith

private lemma orbit_contradiction {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (E2_min E2_max H0_min H0_max : Finset (Finset (Fin 5)))
    (hE2_min : E2_min ⊆ edgeSet M) (hE2_max : edgeSet M ⊆ E2_max)
    (hH0_min : H0_min ⊆ zeroCompSet M) (hH0_max : zeroCompSet M ⊆ H0_max)
    (den : ℕ) (w : Fin 5 → ℕ) (cw x4w x6w : Finset (Finset (Fin 5))) (sw const : ℕ)
    (hcoeff_dec : ∀ S : Finset (Fin 5), 2 ≤ S.card → (S.card = 2 → S ∈ E2_max) →
      (H0_min.filter fun e ↦ S ∩ e = ∅).card = 0 →
      den ≤ (∑ i ∈ S, w i) + (∑ e ∈ cw, if S ∩ e = ∅ then 1 else 0) +
        (if S.card = 2 then (if S ∈ x4w ∪ x6w then 1 else 0) else 0))
    (hcw_sub : cw ⊆ E2_min)
    (hx4_sub : x4w ⊆ E2_min) (hx4_disj : ∀ e ∈ x4w, ∃ f ∈ E2_min, Disjoint e f)
    (hx6_sub : x6w ⊆ E2_min) (hx6_disj : Disjoint x6w H0_max)
    (hsw : ∑ i : Fin 5, w i = sw)
    (hconst : 6 * cw.card + 4 * x4w.card + 6 * x6w.card ≤ const)
    (hxdisj : Disjoint x4w x6w)
    (h43 : sw * 43 + const < den * 78) (h44 : sw * 44 + const < den * 80)
    (h45 : 5 * sw ≤ 9 * den ∧ 5 * (sw * 45 + const) < den * (9 * 45 + 1)) : False := by
  let cw_fn : Finset (Fin 5) → ℕ := fun e ↦ if e ∈ cw then 1 else 0
  let xw_fn : Finset (Fin 5) → ℕ := fun e ↦ if e ∈ x4w ∪ x6w then 1 else 0
  have hE2_pairs : edgeSet M ⊆ pairs5 := Finset.filter_subset _ _
  have hcw_pairs : cw ⊆ pairs5 :=
    Finset.Subset.trans hcw_sub (Finset.Subset.trans hE2_min hE2_pairs)
  have hcw_rew (S : Finset (Fin 5)) : (∑ e ∈ cw, if S ∩ e = ∅ then 1 else 0) =
      ∑ e ∈ pairs5, if Disjoint S e then cw_fn e else 0 := by
    have h0 : (∑ e ∈ cw, if S ∩ e = ∅ then 1 else 0) =
        ∑ e ∈ cw, if Disjoint S e then 1 else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by simp only [Finset.disjoint_iff_inter_eq_empty]
    have h1 : (∑ e ∈ pairs5, if Disjoint S e then cw_fn e else 0) =
        ∑ e ∈ pairs5, if e ∈ cw then (if Disjoint S e then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by simp only [cw_fn]; split_ifs <;> rfl
    rw [h0]; conv_rhs =>
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hcw_pairs]
  have hcoeff : ∀ S : Finset (Fin 5), 0 < supportCount M S →
      den ≤ (∑ i ∈ S, w i) + (∑ e ∈ pairs5, if Disjoint S e then cw_fn e else 0) +
        (if S.card = 2 then xw_fn S else 0) := fun S hS ↦ by
    rw [← hcw_rew S]
    refine hcoeff_dec S (card_ge_two_of_supportCount_pos hempty hsing hS) ?_ ?_
    · exact fun hS2 ↦ hE2_max (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2⟩, hS⟩)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e he hinter ↦ not_disjoint_of_mem_zeroCompSet (hH0_min he) hS
        (Finset.disjoint_iff_inter_eq_empty.mpr hinter)
  have hbound := weighted_bound_5 hM den w cw_fn xw_fn hcoeff
  have hcw_le : ∑ e ∈ pairs5, cw_fn e * compCount M e ≤ 6 * cw.card := by
    dsimp only [cw_fn]; rw [sum_pairs5_ite_mem hcw_pairs]
    exact (Finset.sum_le_sum fun e he ↦
      compCount_le_six_of_mem_edgeSet (by omega) hM (hE2_min (hcw_sub he))).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hxw_le : ∑ e ∈ pairs5, xw_fn e * supportCount M e ≤ 4 * x4w.card + 6 * x6w.card := by
    have hunion : x4w ∪ x6w ⊆ pairs5 := Finset.union_subset
      (Finset.Subset.trans hx4_sub (Finset.Subset.trans hE2_min hE2_pairs))
      (Finset.Subset.trans hx6_sub (Finset.Subset.trans hE2_min hE2_pairs))
    dsimp only [xw_fn]; rw [sum_pairs5_ite_mem hunion, Finset.sum_union hxdisj]
    have hx4_le : ∑ e ∈ x4w, supportCount M e ≤ 4 * x4w.card :=
      (Finset.sum_le_sum fun e he ↦ by
        obtain ⟨f, hf, hdisj⟩ := hx4_disj e he
        exact supportCount_le_four_of_disjoint (by omega) hM
          (hE2_min (hx4_sub he)) (hE2_min hf) hdisj).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    have hx6_le : ∑ e ∈ x6w, supportCount M e ≤ 6 * x6w.card :=
      (Finset.sum_le_sum fun e he ↦ by
        have he_mem : e ∈ edgeSet M := hE2_min (hx6_sub he)
        have hcomp_pos : 0 < compCount M e := by
          by_contra h0
          exact Finset.disjoint_left.mp hx6_disj he
            (hH0_max (Finset.mem_filter.mpr ⟨he_mem, by omega⟩))
        exact supportCount_le_six_of_compCount_pos (by omega) hM he_mem hcomp_pos).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    omega
  rw [hsw] at hbound; exact upper_arith hq ha (by omega) h43 h44 h45

/-! ### 3. Row Permutations, Triangle Elimination, and $C_5$ Elimination -/

private def permMat {q a : ℕ} (M : Fin 5 → Fin q → Fin a) (σ : Equiv.Perm (Fin 5)) :
    Fin 5 → Fin q → Fin a := fun i j ↦ M (σ i) j

private lemma permMat_mem_matClass {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (hM : M ∈ MatClass 5 q Finset.univ) (σ : Equiv.Perm (Fin 5)) :
    permMat M σ ∈ MatClass 5 q Finset.univ := by
  rcases (mem_matClass_iff).mp hM with ⟨hmem, hprop, hcomp⟩
  refine (mem_matClass_iff).mpr ⟨fun i j ↦ hmem (σ i) j,
    ⟨fun i _ _ h ↦ hprop.1 (σ i) h, fun j _ _ h ↦ σ.injective (hprop.2 j h)⟩, ?_⟩
  intro c₁ hc₁ c₂ hc₂ hne
  rcases hcomp c₁ hc₁ c₂ hc₂ hne with ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
  · exact Or.inl ⟨σ.symm i, j₁, j₂, by simp [permMat, h1], by simp [permMat, h2]⟩
  · exact Or.inr ⟨j, σ.symm i₁, σ.symm i₂, by simp [permMat, h1], by simp [permMat, h2]⟩

private lemma rowSupport_permMat {q a : ℕ} (M : Fin 5 → Fin q → Fin a)
    (σ : Equiv.Perm (Fin 5)) (c : Fin a) (S : Finset (Fin 5)) :
    rowSupport (permMat M σ) c = S ↔ rowSupport M c = S.image σ := by
  constructor
  · intro h; ext i; rw [Finset.mem_image]
    refine ⟨fun hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩, fun ⟨x, hx, hxi⟩ ↦ ?_⟩
    · rw [← h, mem_rowSupport_iff]; simpa [permMat] using mem_rowSupport_iff.mp hi
    · subst hxi; rw [← h, mem_rowSupport_iff] at hx; exact mem_rowSupport_iff.mpr hx
  · intro h; ext i; rw [mem_rowSupport_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ?_⟩
    · have hmem : σ i ∈ rowSupport M c := mem_rowSupport_iff.mpr ⟨j, hj⟩
      rw [h, Finset.mem_image] at hmem
      rcases hmem with ⟨x, hx, hxi⟩; exact σ.injective hxi ▸ hx
    · have hmem : σ i ∈ S.image σ := Finset.mem_image_of_mem σ hi
      rw [← h, mem_rowSupport_iff] at hmem; exact hmem

private lemma supportCount_permMat {q a : ℕ} (M : Fin 5 → Fin q → Fin a)
    (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    supportCount (permMat M σ) S = supportCount M (S.image σ) := by
  simp only [supportCount_eq_card]; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact rowSupport_permMat M σ c S

private lemma compCount_permMat {q a : ℕ} (M : Fin 5 → Fin q → Fin a)
    (σ : Equiv.Perm (Fin 5)) (e : Finset (Fin 5)) :
    compCount (permMat M σ) e = compCount M (e.image σ) := by
  simp only [compCount]
  refine Finset.sum_bij (fun S _ ↦ S.image σ) ?_ ?_ ?_ (fun S _ ↦ supportCount_permMat M σ S)
  · intro S hS; rw [Finset.mem_powerset] at hS ⊢; intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨x', hx', hx'eq⟩
    exact (Finset.mem_sdiff.mp (hS hx)).2 (σ.injective hx'eq ▸ hx')
  · intro S₁ _ S₂ _ h; ext x
    have : σ x ∈ S₁.image σ ↔ σ x ∈ S₂.image σ := by rw [h]
    simpa [Finset.mem_image, σ.injective.eq_iff] using this
  · intro T hT; rw [Finset.mem_powerset] at hT
    refine ⟨T.image σ.symm, Finset.mem_powerset.mpr ?_, by ext y; simp [Finset.mem_image]⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxe ↦
      (Finset.mem_sdiff.mp (hT hy)).2 (by simpa using Finset.mem_image_of_mem σ hxe)⟩

private lemma mem_edgeSet_permMat {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    {σ : Equiv.Perm (Fin 5)} {e : Finset (Fin 5)} :
    e ∈ edgeSet (permMat M σ) ↔ e.image σ ∈ edgeSet M := by
  simp only [edgeSet, pairs5, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_image_of_injective _ σ.injective, supportCount_permMat]

private lemma mem_zeroCompSet_permMat {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    {σ : Equiv.Perm (Fin 5)} {e : Finset (Fin 5)} :
    e ∈ zeroCompSet (permMat M σ) ↔ e.image σ ∈ zeroCompSet M := by
  simp only [zeroCompSet, Finset.mem_filter, mem_edgeSet_permMat, compCount_permMat]

private lemma permMat_empty {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h : supportCount M ∅ = 0) (σ : Equiv.Perm (Fin 5)) : supportCount (permMat M σ) ∅ = 0 := by
  rw [supportCount_permMat, Finset.image_empty, h]

private lemma permMat_sing {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h : ∀ i : Fin 5, supportCount M {i} = 0) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    supportCount (permMat M σ) {i} = 0 := by
  rw [supportCount_permMat, Finset.image_singleton, h (σ i)]

private lemma permMat_zeroComp_empty {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h : zeroCompSet M = ∅) (σ : Equiv.Perm (Fin 5)) : zeroCompSet (permMat M σ) = ∅ := by
  ext e; simp only [mem_zeroCompSet_permMat, h, Finset.notMem_empty]

private lemma permMat_notri {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (σ : Equiv.Perm (Fin 5)) :
    ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet (permMat M σ) ∧ {u, w} ∈ edgeSet (permMat M σ) ∧
        {v, w} ∈ edgeSet (permMat M σ)) := fun u v w huv huw hvw ⟨h1, h2, h3⟩ ↦ by
  rw [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton] at h1 h2 h3
  exact h (σ u) (σ v) (σ w) (σ.injective.ne huv) (σ.injective.ne huw)
    (σ.injective.ne hvw) ⟨h1, h2, h3⟩

private def pairPerm (u v : Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap (1 : Fin 5) (Equiv.swap (0 : Fin 5) u v)).trans (Equiv.swap (0 : Fin 5) u)

private lemma pairPerm_zero (u v : Fin 5) (huv : u ≠ v) : pairPerm u v 0 = u := by
  change Equiv.swap (0 : Fin 5) u (Equiv.swap (1 : Fin 5) (Equiv.swap (0 : Fin 5) u v) 0) = u
  have h1 : Equiv.swap (0 : Fin 5) u v ≠ 0 := fun h ↦ by
    have h' : v = u := by simpa using congrArg (Equiv.swap (0 : Fin 5) u) h
    exact huv h'.symm
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm, Equiv.swap_apply_left]

private lemma pairPerm_one (u v : Fin 5) : pairPerm u v 1 = v := by
  change Equiv.swap (0 : Fin 5) u (Equiv.swap (1 : Fin 5) (Equiv.swap (0 : Fin 5) u v) 1) = v
  rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

private lemma pairPerm_image_zero_one {u v : Fin 5} (huv : u ≠ v) :
    ({0, 1} : Finset (Fin 5)).image (pairPerm u v) = {u, v} := by
  ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨_, h, hx⟩ ↦ hx ▸ h.elim (fun e ↦ Or.inl (e ▸ pairPerm_zero u v huv))
      (fun e ↦ Or.inr (e ▸ pairPerm_one u v)),
    fun h ↦ h.elim (fun e ↦ ⟨0, Or.inl rfl, e ▸ pairPerm_zero u v huv⟩)
      (fun e ↦ ⟨1, Or.inr rfl, e ▸ pairPerm_one u v⟩)⟩

private def triplePerm (u v w : Fin 5) : Equiv.Perm (Fin 5) :=
  let σ₁ := pairPerm u v; (Equiv.swap (2 : Fin 5) (σ₁.symm w)).trans σ₁

private lemma triplePerm_apply {u v w : Fin 5} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    triplePerm u v w 0 = u ∧ triplePerm u v w 1 = v ∧ triplePerm u v w 2 = w := by
  let σ₁ := pairPerm u v
  have h0 : σ₁.symm w ≠ 0 := fun h ↦
    huw (by simpa [σ₁, pairPerm_zero u v huv] using congrArg σ₁ h.symm)
  have h1 : σ₁.symm w ≠ 1 := fun h ↦
    hvw (by simpa [σ₁, pairPerm_one u v] using congrArg σ₁ h.symm)
  refine ⟨?_, ?_, ?_⟩
  · change σ₁ (Equiv.swap 2 (σ₁.symm w) 0) = u
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) h0.symm]; exact pairPerm_zero u v huv
  · change σ₁ (Equiv.swap 2 (σ₁.symm w) 1) = v
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm]; exact pairPerm_one u v
  · change σ₁ (Equiv.swap 2 (σ₁.symm w) 2) = w
    rw [Equiv.swap_apply_left, σ₁.apply_symm_apply]

private def mkE2 (l : List (Fin 5 × Fin 5)) : Finset (Finset (Fin 5)) :=
  (l.map fun p ↦ ({p.1, p.2} : Finset (Fin 5))).toFinset

private lemma upper_of_triangle_012 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ edgeSet M) (h02 : ({0, 2} : Finset (Fin 5)) ∈ edgeSet M)
    (h12 : ({1, 2} : Finset (Fin 5)) ∈ edgeSet M) : False := by
  let tri := mkE2 [(0,1),(0,2),(1,2)]
  have hsub : tri ⊆ edgeSet M := fun e he ↦ by
    have hc : ∀ x ∈ tri, x = {0, 1} ∨ x = {0, 2} ∨ x = {1, 2} := by decide
    rcases hc e he with rfl | rfl | rfl <;> assumption
  exact orbit_contradiction hq ha hM hempty hsing tri pairs5 ∅ pairs5
    hsub (Finset.filter_subset _ _) (Finset.empty_subset _)
    (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    2 ![1, 1, 1, 0, 0] tri ∅ ∅ 3 18 (by decide) Finset.Subset.rfl
    (Finset.empty_subset _) (fun _ h ↦ by simp at h) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (by decide) (by decide) (Finset.disjoint_empty_left _)
    (by decide) (by decide) (by decide)

private lemma c5_non_edge_cases : ∀ e : Finset (Fin 5), e.card = 2 →
    e ∉ mkE2 [(0,1),(1,2),(2,3),(3,4),(4,0)] →
    e = {0, 2} ∨ e = {0, 3} ∨ e = {1, 3} ∨ e = {1, 4} ∨ e = {2, 4} := by decide

private lemma upper_of_c5_canonical {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ edgeSet M) (h12 : ({1, 2} : Finset (Fin 5)) ∈ edgeSet M)
    (h23 : ({2, 3} : Finset (Fin 5)) ∈ edgeSet M) (h34 : ({3, 4} : Finset (Fin 5)) ∈ edgeSet M)
    (h40 : ({4, 0} : Finset (Fin 5)) ∈ edgeSet M) : False := by
  let c5 := mkE2 [(0,1),(1,2),(2,3),(3,4),(4,0)]
  have hmin : c5 ⊆ edgeSet M := fun e he ↦ by
    have hc : ∀ x ∈ c5, x = {0,1} ∨ x = {1,2} ∨ x = {2,3} ∨ x = {3,4} ∨ x = {4,0} := by decide
    rcases hc e he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmax : edgeSet M ⊆ c5 := fun e he ↦ by
    by_contra hnot
    rcases c5_non_edge_cases e (card_two_of_mem_edgeSet he) hnot with rfl | rfl | rfl | rfl | rfl
    · exact hnotri 0 1 2 (by decide) (by decide) (by decide) ⟨h01, he, h12⟩
    · exact hnotri 0 3 4 (by decide) (by decide) (by decide)
        ⟨he, by simpa [Finset.pair_comm] using h40, h34⟩
    · exact hnotri 1 2 3 (by decide) (by decide) (by decide) ⟨h12, he, h23⟩
    · exact hnotri 0 1 4 (by decide) (by decide) (by decide)
        ⟨h01, by simpa [Finset.pair_comm] using h40, he⟩
    · exact hnotri 2 3 4 (by decide) (by decide) (by decide) ⟨h23, he, h34⟩
  exact orbit_contradiction hq ha hM hempty hsing c5 c5 ∅ pairs5
    hmin hmax (Finset.empty_subset _)
    (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    6 ![2, 2, 2, 2, 2] c5 ∅ ∅ 10 30 (by decide) Finset.Subset.rfl
    (Finset.empty_subset _) (fun _ h ↦ by simp at h) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (by decide) (by decide) (Finset.disjoint_empty_left _)
    (by decide) (by decide) (by decide)

/-! ### 4. Orbit Lemma for Nonempty `H₀` and `H₀ = ∅` Small-Sum Bound -/

private def codePerm01 (p : Fin 12) : Equiv.Perm (Fin 5) :=
  let s01 : Equiv.Perm (Fin 5) := if p.1 / 6 = 1 then Equiv.swap 0 1 else 1
  let q := p.1 % 6
  let s234 : Equiv.Perm (Fin 5) :=
    if q = 0 then 1 else if q = 1 then Equiv.swap 3 4 else if q = 2 then Equiv.swap 2 3
    else if q = 3 then (Equiv.swap 2 3).trans (Equiv.swap 3 4)
    else if q = 4 then (Equiv.swap 3 4).trans (Equiv.swap 2 3) else Equiv.swap 2 4
  s234.trans s01

private def stateAt {q a : ℕ} (M : Fin 5 → Fin q → Fin a) [DecidablePred (· ∈ edgeSet M)]
    [DecidablePred (· ∈ zeroCompSet M)] (j : Fin 5) : Fin 5 :=
  if ({0, j} : Finset (Fin 5)) ∈ zeroCompSet M then 2
  else if ({0, j} : Finset (Fin 5)) ∈ edgeSet M then 1
  else if ({1, j} : Finset (Fin 5)) ∈ zeroCompSet M then 4
  else if ({1, j} : Finset (Fin 5)) ∈ edgeSet M then 3 else 0

private def badPair (a b : Fin 5) : Bool :=
  (a == 2 && (b == 3 || b == 4)) || (a == 4 && (b == 1 || b == 2))

private def isValidStates (s2 s3 s4 : Fin 5) : Bool :=
  !badPair s2 s3 && !badPair s2 s4 && !badPair s3 s2 &&
  !badPair s3 s4 && !badPair s4 s2 && !badPair s4 s3

private lemma badPair_eq_false (a b : Fin 5) :
    badPair a b = false ↔ (a = 2 → b ≠ 3 ∧ b ≠ 4) ∧ (a = 4 → b ≠ 1 ∧ b ≠ 2) := by
  fin_cases a <;> fin_cases b <;> decide

private def canonicalTriple (k : Fin 12) : Fin 5 × Fin 5 × Fin 5 := match k with
  | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (2, 0, 0) | 3 => (1, 1, 0)
  | 4 => (2, 1, 0) | 5 => (2, 2, 0) | 6 => (1, 1, 1) | 7 => (2, 1, 1)
  | 8 => (2, 2, 1) | 9 => (2, 2, 2) | 10 => (3, 1, 0) | 11 => (3, 1, 1)

private def actState (swap01 : Bool) (s : Fin 5) : Fin 5 :=
  if !swap01 then s else match s with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2

private def permStates (p : Fin 12) (s2 s3 s4 : Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  let sw := p.1 / 6 == 1; let q := p.1 % 6
  let a2 := actState sw s2; let a3 := actState sw s3; let a4 := actState sw s4
  if q = 0 then (a2, a3, a4) else if q = 1 then (a2, a4, a3)
  else if q = 2 then (a3, a2, a4) else if q = 3 then (a4, a2, a3)
  else if q = 4 then (a3, a4, a2) else (a4, a3, a2)

private lemma valid_states_reach_canonical :
    ∀ s2 s3 s4 : Fin 5, isValidStates s2 s3 s4 = true →
      ∃ p : Fin 12, ∃ k : Fin 12, permStates p s2 s3 s4 = canonicalTriple k := by decide

private lemma codePerm01_pair_01 (p : Fin 12) :
    ({0, 1} : Finset (Fin 5)).image (codePerm01 p) = {0, 1} := by revert p; decide

private lemma stateAt_spec {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ zeroCompSet M)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    {u : Fin 5} (hu : u = 2 ∨ u = 3 ∨ u = 4) :
    (({0, u} : Finset (Fin 5)) ∈ edgeSet M ↔ stateAt M u = 1 ∨ stateAt M u = 2) ∧
    (({0, u} : Finset (Fin 5)) ∈ zeroCompSet M ↔ stateAt M u = 2) ∧
    (({1, u} : Finset (Fin 5)) ∈ edgeSet M ↔ stateAt M u = 3 ∨ stateAt M u = 4) ∧
    (({1, u} : Finset (Fin 5)) ∈ zeroCompSet M ↔ stateAt M u = 4) := by
  classical
  have hH0_sub : zeroCompSet M ⊆ edgeSet M := Finset.filter_subset _ _
  have h01e : ({0, 1} : Finset (Fin 5)) ∈ edgeSet M := hH0_sub h01
  have hnot : ¬ (({0, u} : Finset (Fin 5)) ∈ edgeSet M ∧
      ({1, u} : Finset (Fin 5)) ∈ edgeSet M) := fun ⟨h0u, h1u⟩ ↦ by
    rcases hu with rfl | rfl | rfl <;> exact hnotri 0 1 _ (by decide) (by decide) (by decide)
      ⟨h01e, h0u, h1u⟩
  dsimp [stateAt]
  by_cases c0h : ({0, u} : Finset (Fin 5)) ∈ zeroCompSet M
  · have c0e := hH0_sub c0h
    have c1e : ({1, u} : Finset (Fin 5)) ∉ edgeSet M := fun h ↦ hnot ⟨c0e, h⟩
    have c1h : ({1, u} : Finset (Fin 5)) ∉ zeroCompSet M := fun h ↦ c1e (hH0_sub h)
    simp [c0h, c0e, c1e, c1h]
  · by_cases c0e : ({0, u} : Finset (Fin 5)) ∈ edgeSet M
    · have c1e : ({1, u} : Finset (Fin 5)) ∉ edgeSet M := fun h ↦ hnot ⟨c0e, h⟩
      have c1h : ({1, u} : Finset (Fin 5)) ∉ zeroCompSet M := fun h ↦ c1e (hH0_sub h)
      simp [c0h, c0e, c1e, c1h]
    · by_cases c1h : ({1, u} : Finset (Fin 5)) ∈ zeroCompSet M
      · have c1e := hH0_sub c1h; simp [c0h, c0e, c1h, c1e]
      · by_cases c1e : ({1, u} : Finset (Fin 5)) ∈ edgeSet M <;> simp [c0h, c0e, c1h, c1e]

private lemma actState_true_iff (s : Fin 5) :
    ((actState true s = 1 ∨ actState true s = 2) ↔ (s = 3 ∨ s = 4)) ∧
    (actState true s = 2 ↔ s = 4) ∧
    ((actState true s = 3 ∨ actState true s = 4) ↔ (s = 1 ∨ s = 2)) ∧
    (actState true s = 4 ↔ s = 2) := by revert s; decide

private lemma codePerm01_mem_edge_iff {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ zeroCompSet M)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (p : Fin 12) :
    let M' := permMat M (codePerm01 p)
    ∀ j : Fin 3, let v : Fin 5 := ⟨j.1 + 2, by omega⟩
      let st := permStates p (stateAt M 2) (stateAt M 3) (stateAt M 4)
      let s := if j = 0 then st.1 else if j = 1 then st.2.1 else st.2.2
      (({0, v} : Finset (Fin 5)) ∈ edgeSet M' ↔ (s = 1 ∨ s = 2)) ∧
      (({0, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔ s = 2) ∧
      (({1, v} : Finset (Fin 5)) ∈ edgeSet M' ↔ (s = 3 ∨ s = 4)) ∧
      (({1, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔ s = 4) := by
  classical
  intro M' j v st s
  have hp_map : ∀ p₀ : Fin 12, ∀ j₀ : Fin 3, let v₀ : Fin 5 := ⟨j₀.1 + 2, by omega⟩
      (p₀.1 / 6 = 0 → ({0, v₀} : Finset (Fin 5)).image (codePerm01 p₀) = {0, codePerm01 p₀ v₀} ∧
        ({1, v₀} : Finset (Fin 5)).image (codePerm01 p₀) = {1, codePerm01 p₀ v₀}) ∧
      (p₀.1 / 6 = 1 → ({0, v₀} : Finset (Fin 5)).image (codePerm01 p₀) = {1, codePerm01 p₀ v₀} ∧
        ({1, v₀} : Finset (Fin 5)).image (codePerm01 p₀) = {0, codePerm01 p₀ v₀}) := by decide
  have hp_idx : ∀ p₀ : Fin 12, ∀ j₀ : Fin 3, let v₀ : Fin 5 := ⟨j₀.1 + 2, by omega⟩
      (p₀.1 / 6 = 0 ∨ p₀.1 / 6 = 1) ∧
      ((codePerm01 p₀ v₀ = 2 ∧ (∀ a2 a3 a4 : Fin 5, let st₀ := permStates p₀ a2 a3 a4
          (if j₀ = 0 then st₀.1 else if j₀ = 1 then st₀.2.1 else st₀.2.2) =
            actState (p₀.1 / 6 == 1) a2)) ∨
       (codePerm01 p₀ v₀ = 3 ∧ (∀ a2 a3 a4 : Fin 5, let st₀ := permStates p₀ a2 a3 a4
          (if j₀ = 0 then st₀.1 else if j₀ = 1 then st₀.2.1 else st₀.2.2) =
            actState (p₀.1 / 6 == 1) a3)) ∨
       (codePerm01 p₀ v₀ = 4 ∧ (∀ a2 a3 a4 : Fin 5, let st₀ := permStates p₀ a2 a3 a4
          (if j₀ = 0 then st₀.1 else if j₀ = 1 then st₀.2.1 else st₀.2.2) =
            actState (p₀.1 / 6 == 1) a4))) := by decide
  rcases hp_map p j with ⟨hp0, hp1⟩; rcases hp_idx p j with ⟨hpdiv, hbranch⟩
  have hcode : ∃ u : Fin 5, (u = 2 ∨ u = 3 ∨ u = 4) ∧
      codePerm01 p v = u ∧ s = actState (p.1 / 6 == 1) (stateAt M u) := by
    rcases hbranch with ⟨hu, hs⟩ | ⟨hu, hs⟩ | ⟨hu, hs⟩
    · exact ⟨2, Or.inl rfl, hu, hs _ _ _⟩
    · exact ⟨3, Or.inr (Or.inl rfl), hu, hs _ _ _⟩
    · exact ⟨4, Or.inr (Or.inr rfl), hu, hs _ _ _⟩
  rcases hcode with ⟨u, hu_mem, hu_eq, hs_eq⟩
  obtain ⟨he0, hz0, he1, hz1⟩ := stateAt_spec h01 hnotri hu_mem
  have him0 : ({0, v} : Finset (Fin 5)) ∈ edgeSet M' ↔
      ({0, v} : Finset (Fin 5)).image (codePerm01 p) ∈ edgeSet M := mem_edgeSet_permMat
  have himz0 : ({0, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔
      ({0, v} : Finset (Fin 5)).image (codePerm01 p) ∈ zeroCompSet M := mem_zeroCompSet_permMat
  have him1 : ({1, v} : Finset (Fin 5)) ∈ edgeSet M' ↔
      ({1, v} : Finset (Fin 5)).image (codePerm01 p) ∈ edgeSet M := mem_edgeSet_permMat
  have himz1 : ({1, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔
      ({1, v} : Finset (Fin 5)).image (codePerm01 p) ∈ zeroCompSet M := mem_zeroCompSet_permMat
  rcases hpdiv with hd0 | hd1
  · obtain ⟨im0, im1⟩ := hp0 hd0
    have hsw : (p.1 / 6 == 1) = false := by simp [hd0]
    rw [hs_eq, hsw, him0, himz0, him1, himz1, im0, im1, hu_eq]
    simpa [actState] using ⟨he0, hz0, he1, hz1⟩
  · obtain ⟨im0, im1⟩ := hp1 hd1
    have hsw : (p.1 / 6 == 1) = true := by simp [hd1]
    rw [hs_eq, hsw, him0, himz0, him1, himz1, im0, im1, hu_eq]
    obtain ⟨a1, a2, a3, a4⟩ := actState_true_iff (stateAt M u)
    exact ⟨he1.trans a1.symm, hz1.trans a2.symm, he0.trans a3.symm, hz0.trans a4.symm⟩

private lemma orbit_H0_01_valid_states {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ zeroCompSet M)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M)) :
    isValidStates (stateAt M 2) (stateAt M 3) (stateAt M 4) = true := by
  classical
  have hdisj : ∀ e ∈ zeroCompSet M, ∀ f ∈ edgeSet M, ¬ Disjoint e f :=
    fun e he f hf hd ↦ not_disjoint_of_mem_zeroCompSet he (Finset.mem_filter.mp hf).2 hd.symm
  have hpair_disj : ∀ u v : Fin 5, (u = 2 ∨ u = 3 ∨ u = 4) → (v = 2 ∨ v = 3 ∨ v = 4) →
      u ≠ v → Disjoint ({0, u} : Finset (Fin 5)) {1, v} := by decide
  have hbad {u v : Fin 5} (hu : u = 2 ∨ u = 3 ∨ u = 4) (hv : v = 2 ∨ v = 3 ∨ v = 4)
      (huv : u ≠ v) : badPair (stateAt M u) (stateAt M v) = false := by
    rw [badPair_eq_false]; refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_⟩
    · have hz := (stateAt_spec h01 hnotri hu).2.1.mpr h2
      have he := (stateAt_spec h01 hnotri hv).2.2.1
      exact ⟨fun h3 ↦ hdisj _ hz _ (he.mpr (Or.inl h3)) (hpair_disj u v hu hv huv),
             fun h4 ↦ hdisj _ hz _ (he.mpr (Or.inr h4)) (hpair_disj u v hu hv huv)⟩
    · have hz := (stateAt_spec h01 hnotri hu).2.2.2.mpr h4
      have he := (stateAt_spec h01 hnotri hv).1
      exact ⟨fun h1 ↦ hdisj _ hz _ (he.mpr (Or.inl h1)) (hpair_disj v u hv hu huv.symm).symm,
             fun h2 ↦ hdisj _ hz _ (he.mpr (Or.inr h2)) (hpair_disj v u hv hu huv.symm).symm⟩
  have h2 : (2 : Fin 5) = 2 ∨ (2 : Fin 5) = 3 ∨ (2 : Fin 5) = 4 := Or.inl rfl
  have h3 : (3 : Fin 5) = 2 ∨ (3 : Fin 5) = 3 ∨ (3 : Fin 5) = 4 := Or.inr (Or.inl rfl)
  have h4 : (4 : Fin 5) = 2 ∨ (4 : Fin 5) = 3 ∨ (4 : Fin 5) = 4 := Or.inr (Or.inr rfl)
  simp only [isValidStates, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨hbad h2 h3 (by decide), hbad h2 h4 (by decide)⟩, hbad h3 h2 (by decide)⟩,
    hbad h3 h4 (by decide)⟩, hbad h4 h2 (by decide)⟩, hbad h4 h3 (by decide)⟩

private def orbitEdgeSet (k : Fin 12) : Finset (Finset (Fin 5)) := match k with
  | 0 => mkE2 [(0,1)] | 1 | 2 => mkE2 [(0,1),(0,2)] | 3 | 4 | 5 => mkE2 [(0,1),(0,2),(0,3)]
  | 6 | 7 | 8 | 9 => mkE2 [(0,1),(0,2),(0,3),(0,4)] | 10 => mkE2 [(0,1),(0,3),(1,2)]
  | 11 => mkE2 [(0,1),(0,3),(0,4),(1,2)]

private def orbitZeroSet (k : Fin 12) : Finset (Finset (Fin 5)) := match k with
  | 0 | 1 | 3 | 6 | 10 | 11 => mkE2 [(0,1)] | 2 | 4 | 7 => mkE2 [(0,1),(0,2)]
  | 5 | 8 => mkE2 [(0,1),(0,2),(0,3)] | 9 => mkE2 [(0,1),(0,2),(0,3),(0,4)]

private def orbitDen (k : Fin 12) : ℕ := match k with
  | 0 | 1 | 9 | 10 => 4 | 2 | 6 => 5 | _ => 3

private def orbitW (k : Fin 12) : Fin 5 → ℕ := match k with
  | 0 | 1 => ![2, 2, 1, 1, 1] | 2 => ![3, 2, 2, 1, 1] | 3 | 4 | 5 | 8 => ![2, 1, 1, 1, 0]
  | 6 => ![3, 2, 1, 1, 1] | 7 => ![2, 1, 1, 0, 1] | 9 => ![3, 1, 1, 1, 1]
  | 10 => ![2, 2, 1, 1, 1] | 11 => ![2, 1, 0, 1, 1]

private def orbitCW (k : Fin 12) : Finset (Finset (Fin 5)) := match k with
  | 3 => mkE2 [(0,2),(0,3)] | 4 => mkE2 [(0,3)] | 6 => mkE2 [(0,2),(0,3),(0,4)]
  | 7 => mkE2 [(0,4)] | 11 => mkE2 [(0,3),(0,4)] | _ => ∅

private def orbitX4W (k : Fin 12) : Finset (Finset (Fin 5)) :=
  match k with | 10 => mkE2 [(0,3),(1,2)] | _ => ∅

private def orbitX6W (k : Fin 12) : Finset (Finset (Fin 5)) := match k with
  | 1 => mkE2 [(0,2)] | 6 => mkE2 [(0,2),(0,3),(0,4)]
  | 7 => mkE2 [(0,3)] | 8 => mkE2 [(0,4)] | _ => ∅

private def orbitSW (k : Fin 12) : ℕ := match k with
  | 0 | 1 | 9 | 10 => 7 | 2 => 9 | 6 => 8 | _ => 5

private def orbitConst (k : Fin 12) : ℕ := match k with
  | 1 | 4 | 8 => 6 | 3 | 7 | 11 => 12 | 6 => 36 | 10 => 8 | _ => 0

private lemma orbitData_arith : ∀ k : Fin 12,
    ∑ i : Fin 5, orbitW k i = orbitSW k ∧
    6 * (orbitCW k).card + 4 * (orbitX4W k).card + 6 * (orbitX6W k).card ≤ orbitConst k ∧
    orbitSW k * 43 + orbitConst k < orbitDen k * 78 ∧
    orbitSW k * 44 + orbitConst k < orbitDen k * 80 ∧
    (5 * orbitSW k ≤ 9 * orbitDen k ∧
      5 * (orbitSW k * 45 + orbitConst k) < orbitDen k * (9 * 45 + 1)) := by decide

private lemma orbitData_sets : ∀ k : Fin 12,
    orbitCW k ⊆ orbitEdgeSet k ∧ orbitX4W k ⊆ orbitEdgeSet k ∧
    (∀ e ∈ orbitX4W k, ∃ f ∈ orbitEdgeSet k, Disjoint e f) ∧
    orbitX6W k ⊆ orbitEdgeSet k ∧ Disjoint (orbitX6W k) (orbitZeroSet k) ∧
    Disjoint (orbitX4W k) (orbitX6W k) ∧
    orbitEdgeSet k ⊆ mkE2 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] ∧
    ({0, 1} : Finset (Fin 5)) ∈ orbitZeroSet k ∧
    orbitZeroSet k ⊆ orbitEdgeSet k := by intro k; fin_cases k <;> decide

private lemma orbit_coeff_ok : ∀ k : Fin 12, ∀ S : Finset (Fin 5),
    2 ≤ S.card → (S.card = 2 → S ∈ orbitEdgeSet k) →
    ((orbitZeroSet k).filter fun e ↦ S ∩ e = ∅).card = 0 →
    orbitDen k ≤ (∑ i ∈ S, orbitW k i) +
      (∑ e ∈ orbitCW k, if S ∩ e = ∅ then 1 else 0) +
      (if S.card = 2 then (if S ∈ orbitX4W k ∪ orbitX6W k then 1 else 0) else 0) := by
  intro k; fin_cases k <;> decide

private lemma orbitEdgeSet_spec : ∀ k : Fin 12, ∀ j : Fin 3,
    let v : Fin 5 := ⟨j.1 + 2, by omega⟩; let st := canonicalTriple k
    let s := if j = 0 then st.1 else if j = 1 then st.2.1 else st.2.2
    (({0, v} : Finset (Fin 5)) ∈ orbitEdgeSet k ↔ (s = 1 ∨ s = 2)) ∧
    (({0, v} : Finset (Fin 5)) ∈ orbitZeroSet k ↔ s = 2) ∧
    (({1, v} : Finset (Fin 5)) ∈ orbitEdgeSet k ↔ (s = 3 ∨ s = 4)) ∧
    (({1, v} : Finset (Fin 5)) ∈ orbitZeroSet k ↔ s = 4) := by
  intro k j; fin_cases k <;> fin_cases j <;> decide

private lemma orbit_H0_01 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (h01 : ({0, 1} : Finset (Fin 5)) ∈ zeroCompSet M) : False := by
  classical
  have hmeet_sub : ∀ e : Finset (Fin 5), e.card = 2 → ¬ Disjoint ({0, 1} : Finset (Fin 5)) e →
      e ∈ mkE2 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] := by decide
  obtain ⟨p, k, hpk⟩ := valid_states_reach_canonical _ _ _ (orbit_H0_01_valid_states h01 hnotri)
  let σ := codePerm01 p; let M' := permMat M σ
  have h01' : ({0, 1} : Finset (Fin 5)) ∈ zeroCompSet M' := by
    rw [mem_zeroCompSet_permMat, codePerm01_pair_01 p]; exact h01
  have hE2_sub' : ∀ e ∈ edgeSet M', e ∈ mkE2 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] :=
    fun e he ↦ hmeet_sub e (card_two_of_mem_edgeSet he) fun hd ↦
      not_disjoint_of_mem_zeroCompSet h01' (Finset.mem_filter.mp he).2 hd.symm
  have hH0_sub' : zeroCompSet M' ⊆ edgeSet M' := Finset.filter_subset _ _
  have hm := codePerm01_mem_edge_iff h01 hnotri p; have hsp := orbitEdgeSet_spec k
  have hiff (j : Fin 3) : let v : Fin 5 := ⟨j.1 + 2, by omega⟩
      (({0, v} : Finset (Fin 5)) ∈ edgeSet M' ↔ ({0, v} : Finset (Fin 5)) ∈ orbitEdgeSet k) ∧
      (({0, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔ ({0, v} : Finset (Fin 5)) ∈ orbitZeroSet k) ∧
      (({1, v} : Finset (Fin 5)) ∈ edgeSet M' ↔ ({1, v} : Finset (Fin 5)) ∈ orbitEdgeSet k) ∧
      (({1, v} : Finset (Fin 5)) ∈ zeroCompSet M' ↔
        ({1, v} : Finset (Fin 5)) ∈ orbitZeroSet k) := by
    have hmj := hm j; have hspj := hsp j; dsimp only at hmj hspj; rw [hpk] at hmj
    exact ⟨hmj.1.trans hspj.1.symm, hmj.2.1.trans hspj.2.1.symm,
      hmj.2.2.1.trans hspj.2.2.1.symm, hmj.2.2.2.trans hspj.2.2.2.symm⟩
  obtain ⟨hcw, hx4, hx4d, hx6, hx6d, hxd, horb_sub, horb01, horb_H0_sub⟩ := orbitData_sets k
  have heq_mem : ∀ e ∈ mkE2 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
      (e ∈ edgeSet M' ↔ e ∈ orbitEdgeSet k) ∧ (e ∈ zeroCompSet M' ↔ e ∈ orbitZeroSet k) := by
    intro e he
    have hcases : ∀ x ∈ mkE2 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
        x = {0, 1} ∨ x = {0, 2} ∨ x = {0, 3} ∨ x = {0, 4} ∨
        x = {1, 2} ∨ x = {1, 3} ∨ x = {1, 4} := by decide
    rcases hcases e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨fun _ ↦ horb_H0_sub horb01, fun _ ↦ hH0_sub' h01'⟩, ⟨fun _ ↦ horb01, fun _ ↦ h01'⟩⟩
    · exact ⟨(hiff 0).1, (hiff 0).2.1⟩
    · exact ⟨(hiff 1).1, (hiff 1).2.1⟩
    · exact ⟨(hiff 2).1, (hiff 2).2.1⟩
    · exact ⟨(hiff 0).2.2.1, (hiff 0).2.2.2⟩
    · exact ⟨(hiff 1).2.2.1, (hiff 1).2.2.2⟩
    · exact ⟨(hiff 2).2.2.1, (hiff 2).2.2.2⟩
  have hE2_eq : edgeSet M' = orbitEdgeSet k := Finset.ext fun e ↦
    ⟨fun he ↦ (heq_mem e (hE2_sub' e he)).1.mp he, fun he ↦ (heq_mem e (horb_sub he)).1.mpr he⟩
  have hH0_eq : zeroCompSet M' = orbitZeroSet k := Finset.ext fun e ↦
    ⟨fun he ↦ (heq_mem e (hE2_sub' e (hH0_sub' he))).2.mp he,
     fun he ↦ (heq_mem e (horb_sub (horb_H0_sub he))).2.mpr he⟩
  obtain ⟨hsw, hconst, h43, h44, h45⟩ := orbitData_arith k
  exact orbit_contradiction hq ha (permMat_mem_matClass hM σ) (permMat_empty hempty σ)
    (permMat_sing hsing σ) (orbitEdgeSet k) (orbitEdgeSet k) (orbitZeroSet k) (orbitZeroSet k)
    (hE2_eq ▸ Finset.Subset.rfl) (hE2_eq ▸ Finset.Subset.rfl)
    (hH0_eq ▸ Finset.Subset.rfl) (hH0_eq ▸ Finset.Subset.rfl)
    (orbitDen k) (orbitW k) (orbitCW k) (orbitX4W k) (orbitX6W k) (orbitSW k) (orbitConst k)
    (orbit_coeff_ok k) hcw hx4 hx4d hx6 hx6d hsw hconst hxd h43 h44 h45

private lemma upper_of_empty_H0_small {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hsum18 : ∑ e ∈ edgeSet M, supportCount M e ≤ 18) : False := by
  classical
  have hcoeff : ∀ S : Finset (Fin 5), 0 < supportCount M S →
      3 ≤ (∑ _i ∈ S, (1 : ℕ)) + (∑ e ∈ pairs5, if Disjoint S e then (0 : ℕ) else 0) +
        (if S.card = 2 then (if S ∈ edgeSet M then 1 else 0) else 0) := fun S hS ↦ by
    have hcard := card_ge_two_of_supportCount_pos hempty hsing hS
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    by_cases h2 : S.card = 2
    · have hmem : S ∈ edgeSet M :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hS⟩
      simp [h2, hmem]
    · simp [h2]; omega
  have hbound := weighted_bound_5 hM 3 (fun _ ↦ 1) (fun _ ↦ 0)
    (fun e ↦ if e ∈ edgeSet M then 1 else 0) hcoeff
  have hsw : ∑ _i : Fin 5, (1 : ℕ) = 5 := by decide
  have hsub : edgeSet M ⊆ pairs5 := Finset.filter_subset _ _
  have hxw_le : ∑ e ∈ pairs5, (if e ∈ edgeSet M then 1 else 0) * supportCount M e ≤ 18 := by
    rw [sum_pairs5_ite_mem hsub]; exact hsum18
  simp only [zero_mul, Finset.sum_const_zero, add_zero, hsw] at hbound
  exact upper_arith hq ha (by omega : 3 * a ≤ 5 * q + 18) (by decide) (by decide) (by decide)

/-! ### 5. Empty-`H₀` Classification and Final Theorem -/

private def deg5 {q a : ℕ} (M : Fin 5 → Fin q → Fin a) [DecidablePred (· ∈ edgeSet M)]
    (u : Fin 5) : ℕ :=
  (Finset.univ.filter fun v : Fin 5 ↦ v ≠ u ∧ ({u, v} : Finset (Fin 5)) ∈ edgeSet M).card

private lemma deg5_eq_filter_mem {q a : ℕ} (M : Fin 5 → Fin q → Fin a)
    [DecidablePred (· ∈ edgeSet M)] (u : Fin 5) :
    deg5 M u = ((edgeSet M).filter fun e ↦ u ∈ e).card := by
  rw [deg5]
  refine Finset.card_bij (fun v _ ↦ ({u, v} : Finset (Fin 5)))
    (fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2.2, Finset.mem_insert_self u {v}⟩)
    (fun v₁ hv₁ v₂ _ heq ↦ by
      rcases Finset.mem_insert.mp
        (heq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v₁))) with rfl | h2
      · exact False.elim ((Finset.mem_filter.mp hv₁).2.1 rfl)
      · exact Finset.mem_singleton.mp h2)
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heE, hue⟩
      have hce : (e.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hue, card_two_of_mem_edgeSet heE]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hce
      have hins : insert u (e.erase u) = e := Finset.insert_erase hue; rw [hv] at hins
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp (hv ▸ Finset.mem_singleton_self v)).1, hins ▸ heE⟩, hins⟩)

private lemma sum_deg5_eq_two_mul_card {q a : ℕ} (M : Fin 5 → Fin q → Fin a)
    [DecidablePred (· ∈ edgeSet M)] : ∑ u : Fin 5, deg5 M u = 2 * (edgeSet M).card := by
  simp_rw [deg5_eq_filter_mem, Finset.card_filter]; rw [Finset.sum_comm]
  have h2 (e) (he : e ∈ edgeSet M) : (∑ u : Fin 5, if u ∈ e then 1 else 0) = 2 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one, card_two_of_mem_edgeSet he]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_other_nbr {q a : ℕ} {M : Fin 5 → Fin q → Fin a}
    (hdeg : ∀ u : Fin 5, deg5 M u = 2) {v w : Fin 5} (hvw : v ≠ w)
    (hvwE : ({v, w} : Finset (Fin 5)) ∈ edgeSet M) :
    ∃ x : Fin 5, x ≠ v ∧ x ≠ w ∧ ({v, x} : Finset (Fin 5)) ∈ edgeSet M := by
  classical
  have hw_m : w ∈ Finset.univ.filter (fun u : Fin 5 ↦ u ≠ v ∧ {v, u} ∈ edgeSet M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.symm, hvwE⟩
  have hpos : 0 < ((Finset.univ.filter (fun u : Fin 5 ↦ u ≠ v ∧
      {v, u} ∈ edgeSet M)).erase w).card := by
    rw [Finset.card_erase_of_mem hw_m, ← deg5, hdeg v]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_filter.mp (Finset.mem_erase.mp hx).2 with ⟨_, hxv, hxE⟩
  exact ⟨x, hxv, (Finset.mem_erase.mp hx).1, hxE⟩

private lemma supportCount_le_six_of_empty_H0 {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hH0 : zeroCompSet M = ∅) {e : Finset (Fin 5)} (he : e ∈ edgeSet M) :
    supportCount M e ≤ 6 := by
  have hpos : 0 < compCount M e := by
    by_contra h0; have : e ∈ zeroCompSet M := Finset.mem_filter.mpr ⟨he, by omega⟩
    rw [hH0] at this; simp at this
  exact supportCount_le_six_of_compCount_pos hq hM he hpos

private lemma nodup5 {p q r s t : Fin 5} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hpt : p ≠ t) (hqr : q ≠ r) (hqs : q ≠ s) (hqt : q ≠ t) (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) : [p, q, r, s, t].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hpq, hpr, hps, hpt⟩, ⟨hqr, hqs, hqt⟩, ⟨hrs, hrt⟩, hst⟩

private lemma upper_of_empty_H0_maxDeg_le_two {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (hnoC5 : ∀ a0 a1 a2 a3 a4 : Fin 5, [a0, a1, a2, a3, a4].Nodup →
      ¬ ({a0, a1} ∈ edgeSet M ∧ {a1, a2} ∈ edgeSet M ∧ {a2, a3} ∈ edgeSet M ∧
         {a3, a4} ∈ edgeSet M ∧ {a4, a0} ∈ edgeSet M))
    (hdeg : ∀ u : Fin 5, deg5 M u ≤ 2) : False := by
  classical
  have hcard_le4 : (edgeSet M).card ≤ 4 := by
    by_contra hlt
    have hsum_deg := sum_deg5_eq_two_mul_card M
    have heq2 : ∀ u : Fin 5, deg5 M u = 2 := fun u ↦ by
      by_contra hne
      have hrest : ∑ v ∈ Finset.univ.erase u, deg5 M v ≤ 8 :=
        (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by
          rw [Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      have := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (deg5 M) (Finset.mem_univ u)
      have := hdeg u; omega
    have h0_card : (Finset.univ.filter fun v : Fin 5 ↦ v ≠ 0 ∧ {0, v} ∈ edgeSet M).card = 2 := by
      rw [← deg5]; exact heq2 0
    obtain ⟨v₁, v₂, hv₁₂, h0_eq⟩ := Finset.card_eq_two.mp h0_card
    obtain ⟨hv₁₀, h0v₁⟩ := (Finset.mem_filter.mp (h0_eq ▸ Finset.mem_insert_self v₁ {v₂})).2
    obtain ⟨hv₂₀, h0v₂⟩ := (Finset.mem_filter.mp
      (h0_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v₂)))).2
    have h0_nbrs : ∀ w : Fin 5, w ≠ 0 → ({0, w} : Finset (Fin 5)) ∈ edgeSet M →
        w = v₁ ∨ w = v₂ := fun w hw0 hwE ↦ by
      simpa using (h0_eq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw0, hwE⟩ : w ∈ ({v₁, v₂} : Finset (Fin 5)))
    have hc : (Finset.univ \ ({0, v₁, v₂} : Finset (Fin 5))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [Ne.symm hv₁₀, Ne.symm hv₂₀]), Finset.card_pair hv₁₂]
    obtain ⟨v₃, v₄, hv₃₄, hv₃₄_eq⟩ := Finset.card_eq_two.mp hc
    have hv₃_m := hv₃₄_eq ▸ Finset.mem_insert_self v₃ {v₄}
    have hv₄_m := hv₃₄_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v₄))
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hv₃_m hv₄_m
    obtain ⟨hv₃₀, hv₃₁, hv₃₂⟩ := hv₃_m; obtain ⟨hv₄₀, hv₄₁, hv₄₂⟩ := hv₄_m
    have h0v₃_not : ({0, v₃} : Finset (Fin 5)) ∉ edgeSet M := fun h ↦
      (h0_nbrs v₃ hv₃₀ h).elim hv₃₁ hv₃₂
    have h0v₄_not : ({0, v₄} : Finset (Fin 5)) ∉ edgeSet M := fun h ↦
      (h0_nbrs v₄ hv₄₀ h).elim hv₄₁ hv₄₂
    have huniv (x : Fin 5) : x = 0 ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄ := by
      by_cases hx : x ∈ ({0, v₁, v₂} : Finset (Fin 5))
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inr (Or.inl h))
            (fun h ↦ Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h))))
      · have hx' : x ∈ ({v₃, v₄} : Finset (Fin 5)) :=
          hv₃₄_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        exact (Finset.mem_insert.mp hx').elim (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))))
    have hv₃₄_in : ({v₃, v₄} : Finset (Fin 5)) ∈ edgeSet M := by
      by_contra hcd_not
      have hsub_12 : ∀ v, v = v₃ ∨ v = v₄ → ({v₁, v} : Finset (Fin 5)) ∈ edgeSet M := fun v hv ↦ by
        have hv0 : ({0, v} : Finset (Fin 5)) ∉ edgeSet M := hv.elim (· ▸ h0v₃_not) (· ▸ h0v₄_not)
        have hsub : Finset.univ.filter (fun u : Fin 5 ↦ u ≠ v ∧ {v, u} ∈ edgeSet M) ⊆ {v₁, v₂} := by
          intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, huv, huE⟩
          rcases huniv u with hu0 | hu1 | hu2 | hu3 | hu4
          · exact False.elim (hv0 (by simpa [Finset.pair_comm, hu0] using huE))
          · exact hu1 ▸ Finset.mem_insert_self _ _
          · exact hu2 ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
          · rcases hv with rfl | rfl
            · exact False.elim (huv hu3)
            · exact False.elim (hcd_not (by simpa [Finset.pair_comm, hu3] using huE))
          · rcases hv with rfl | rfl
            · exact False.elim (hcd_not (hu4 ▸ huE))
            · exact False.elim (huv hu4)
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hv₁₂, ← deg5,
          heq2 v])
        simpa [Finset.pair_comm] using
          (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self v₁ {v₂})).2.2
      have hv₁_sub : ({0, v₃, v₄} : Finset (Fin 5)) ⊆
          Finset.univ.filter (fun u : Fin 5 ↦ u ≠ v₁ ∧ {v₁, u} ∈ edgeSet M) := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | h | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hv₁₀,
            by simpa [Finset.pair_comm] using h0v₁⟩
        · exact h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₃₁, hsub_12 v₃ (Or.inl rfl)⟩
        · exact h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₄₁, hsub_12 v₄ (Or.inr rfl)⟩
      have h3c : ({0, v₃, v₄} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hv₃₀, Ne.symm hv₄₀]),
          Finset.card_pair hv₃₄]
      have := Finset.card_le_card hv₁_sub; rw [h3c, ← deg5, heq2 v₁] at this; omega
    obtain ⟨x, hxv₃, hxv₄, hv₃x⟩ := exists_other_nbr heq2 hv₃₄ hv₃₄_in
    obtain ⟨y, hyv₄, hyv₃, hv₄y⟩ := exists_other_nbr heq2 hv₃₄.symm
      (by simpa [Finset.pair_comm] using hv₃₄_in)
    have hx12 : x = v₁ ∨ x = v₂ := by
      rcases huniv x with h | h | h | h | h
      · exact False.elim (h0v₃_not (by simpa [Finset.pair_comm, h] using hv₃x))
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hxv₃ h)
      · exact False.elim (hxv₄ h)
    have hy12 : y = v₁ ∨ y = v₂ := by
      rcases huniv y with h | h | h | h | h
      · exact False.elim (h0v₄_not (by simpa [Finset.pair_comm, h] using hv₄y))
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hyv₃ h)
      · exact False.elim (hyv₄ h)
    rcases hx12 with hx | hx <;> rcases hy12 with hy | hy
    · exact hnotri v₁ v₃ v₄ (Ne.symm hv₃₁) (Ne.symm hv₄₁) hv₃₄
        ⟨by simpa [Finset.pair_comm, hx] using hv₃x,
         by simpa [Finset.pair_comm, hy] using hv₄y, hv₃₄_in⟩
    · exact hnoC5 0 v₁ v₃ v₄ v₂ (nodup5 (Ne.symm hv₁₀) (Ne.symm hv₃₀) (Ne.symm hv₄₀)
        (Ne.symm hv₂₀) (Ne.symm hv₃₁) (Ne.symm hv₄₁) hv₁₂ hv₃₄ hv₃₂ hv₄₂)
        ⟨h0v₁, by simpa [Finset.pair_comm, hx] using hv₃x, hv₃₄_in,
          hy ▸ hv₄y, by simpa [Finset.pair_comm] using h0v₂⟩
    · exact hnoC5 0 v₂ v₃ v₄ v₁ (nodup5 (Ne.symm hv₂₀) (Ne.symm hv₃₀) (Ne.symm hv₄₀)
        (Ne.symm hv₁₀) (Ne.symm hv₃₂) (Ne.symm hv₄₂) hv₁₂.symm hv₃₄ hv₃₁ hv₄₁)
        ⟨h0v₂, by simpa [Finset.pair_comm, hx] using hv₃x, hv₃₄_in,
          hy ▸ hv₄y, by simpa [Finset.pair_comm] using h0v₁⟩
    · exact hnotri v₂ v₃ v₄ (Ne.symm hv₃₂) (Ne.symm hv₄₂) hv₃₄
        ⟨by simpa [Finset.pair_comm, hx] using hv₃x,
         by simpa [Finset.pair_comm, hy] using hv₄y, hv₃₄_in⟩
  by_cases hcard3 : (edgeSet M).card ≤ 3
  · exact upper_of_empty_H0_small hq ha hM hempty hsing <|
      (Finset.sum_le_sum fun e he ↦ supportCount_le_six_of_empty_H0 (by omega) hM hH0 he).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]; omega)
  · have hcard4 : (edgeSet M).card = 4 := by omega
    refine upper_of_empty_H0_small hq ha hM hempty hsing <|
      (Finset.sum_le_sum fun e he ↦ ?_).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]; omega : ∑ _e ∈ edgeSet M, 4 ≤ 18)
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (card_two_of_mem_edgeSet he)
    let Eu := (edgeSet M).filter fun f ↦ u ∈ f; let Ev := (edgeSet M).filter fun f ↦ v ∈ f
    have hEu : Eu.card ≤ 2 := by rw [← deg5_eq_filter_mem]; exact hdeg u
    have hEv : Ev.card ≤ 2 := by rw [← deg5_eq_filter_mem]; exact hdeg v
    have h1 : 1 ≤ (Eu ∩ Ev).card := Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨he, Finset.mem_insert_self _ _⟩,
       Finset.mem_filter.mpr ⟨he, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩⟩
    have hunion : (Eu ∪ Ev).card ≤ 3 := by have := Finset.card_union_add_card_inter Eu Ev; omega
    obtain ⟨f, hfE, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : (Eu ∪ Ev).card < (edgeSet M).card)
    refine supportCount_le_four_of_disjoint (by omega) hM he hfE (Finset.disjoint_left.mpr ?_)
    intro z hz hzf; rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hf_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfE, hzf⟩))
    · exact hf_not (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hfE, (Finset.mem_singleton.mp hz) ▸ hzf⟩))

private lemma upper_of_k14 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅) (hE2 : edgeSet M = mkE2 [(0,1),(0,2),(0,3),(0,4)]) : False :=
  orbit_contradiction hq ha hM hempty hsing
    (mkE2 [(0,1),(0,2),(0,3),(0,4)]) (mkE2 [(0,1),(0,2),(0,3),(0,4)]) ∅ ∅
    (hE2 ▸ Finset.Subset.rfl) (hE2 ▸ Finset.Subset.rfl) (Finset.empty_subset _)
    (hH0 ▸ Finset.Subset.rfl) 4 ![2, 1, 1, 1, 1] (mkE2 [(0,1),(0,2),(0,3),(0,4)]) ∅
    (mkE2 [(0,1),(0,2),(0,3),(0,4)]) 6 48 (by decide) Finset.Subset.rfl (Finset.empty_subset _)
    (fun _ h ↦ by simp at h) Finset.Subset.rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma upper_of_k23_full {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hE2 : edgeSet M = mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]) : False :=
  orbit_contradiction hq ha hM hempty hsing
    (mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]) (mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])
    ∅ ∅ (hE2 ▸ Finset.Subset.rfl) (hE2 ▸ Finset.Subset.rfl) (Finset.empty_subset _)
    (hH0 ▸ Finset.Subset.rfl) 3 ![0, 2, 1, 1, 1] (mkE2 [(1,2),(1,3),(1,4)]) ∅ ∅ 5 18
    (by decide) (by decide) (Finset.empty_subset _) (fun _ h ↦ by simp at h)
    (Finset.empty_subset _) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma upper_of_k23_minus14 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hE2 : edgeSet M = mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3)]) : False :=
  orbit_contradiction hq ha hM hempty hsing
    (mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3)]) (mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3)])
    ∅ ∅ (hE2 ▸ Finset.Subset.rfl) (hE2 ▸ Finset.Subset.rfl) (Finset.empty_subset _)
    (hH0 ▸ Finset.Subset.rfl) 3 ![1, 1, 1, 1, 1] (mkE2 [(0,4),(1,2)]) (mkE2 [(0,2)]) ∅ 5 16
    (by decide) (by decide) (by decide) (by decide) (Finset.empty_subset _)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma swap_k23_fwd : ∀ k : Fin 5, (k = 2 ∨ k = 3 ∨ k = 4) → ∀ e : Finset (Fin 5),
    e.image (Equiv.swap k 4) ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] →
    e.image (Equiv.swap k 4) ≠ {1, k} → e ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3)] := by decide

private lemma swap_k23_rev : ∀ k : Fin 5, (k = 2 ∨ k = 3 ∨ k = 4) →
    ∀ e ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3)],
      e.image (Equiv.swap k 4) ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] ∧
      e.image (Equiv.swap k 4) ≠ {1, k} := by decide

private lemma k23_elts : ∀ x ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
    x = {0,2} ∨ x = {0,3} ∨ x = {0,4} ∨ x = {1,2} ∨ x = {1,3} ∨ x = {1,4} := by decide

private lemma upper_of_k23_minus_edge {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅) (hsub : edgeSet M ⊆ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])
    (h02 : ({0, 2} : Finset (Fin 5)) ∈ edgeSet M) (h03 : ({0, 3} : Finset (Fin 5)) ∈ edgeSet M)
    (h04 : ({0, 4} : Finset (Fin 5)) ∈ edgeSet M) (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (hk_not : ({1, k} : Finset (Fin 5)) ∉ edgeSet M)
    (h12 : k ≠ 2 → ({1, 2} : Finset (Fin 5)) ∈ edgeSet M)
    (h13 : k ≠ 3 → ({1, 3} : Finset (Fin 5)) ∈ edgeSet M)
    (h14 : k ≠ 4 → ({1, 4} : Finset (Fin 5)) ∈ edgeSet M) : False := by
  let τ := Equiv.swap k 4
  refine upper_of_k23_minus14 hq ha (permMat_mem_matClass hM τ)
    (permMat_empty hempty τ) (permMat_sing hsing τ) (permMat_zeroComp_empty hH0 τ) ?_
  have hmem_k23 : ∀ x ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)], x ≠ {1, k} →
      x ∈ edgeSet M := fun x hx hxne ↦ by
    rcases k23_elts x hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h02
    · exact h03
    · exact h04
    · exact h12 (fun h ↦ hxne (by rw [h]))
    · exact h13 (fun h ↦ hxne (by rw [h]))
    · exact h14 (fun h ↦ hxne (by rw [h]))
  ext e; rw [mem_edgeSet_permMat]
  refine ⟨fun he ↦ swap_k23_fwd k hk e (hsub he) (fun h ↦ hk_not (h ▸ he)), fun he ↦ ?_⟩
  obtain ⟨hm, hne⟩ := swap_k23_rev k hk e he; exact hmem_k23 _ hm hne

private lemma upper_of_four_edges_star {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅) {e1 e2 e3 e4 : Finset (Fin 5)}
    (h1 : e1 ∈ edgeSet M) (h2 : e2 ∈ edgeSet M) (h3 : e3 ∈ edgeSet M) (h4 : e4 ∈ edgeSet M)
    (hd24 : Disjoint e2 e4) (hd34 : Disjoint e3 e4)
    (hsub : edgeSet M ⊆ {e1, e2, e3, e4}) : False := by
  have hx1 := supportCount_le_six_of_empty_H0 (by omega) hM hH0 h1
  have hx2 := supportCount_le_four_of_disjoint (by omega) hM h2 h4 hd24
  have hx3 := supportCount_le_four_of_disjoint (by omega) hM h3 h4 hd34
  have hx4 := supportCount_le_four_of_disjoint (by omega) hM h4 h2 hd24.symm
  have hsum_ins (x) (s : Finset (Finset (Fin 5))) :
      ∑ y ∈ insert x s, supportCount M y ≤ supportCount M x + ∑ y ∈ s, supportCount M y := by
    by_cases hx : x ∈ s; · rw [Finset.insert_eq_of_mem hx]; omega
    · rw [Finset.sum_insert hx]
  have hsum18 : ∑ e ∈ edgeSet M, supportCount M e ≤ 18 :=
    calc ∑ e ∈ edgeSet M, supportCount M e
        ≤ ∑ e ∈ ({e1, e2, e3, e4} : Finset (Finset (Fin 5))), supportCount M e :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ supportCount M e1 + (supportCount M e2 + (supportCount M e3 + supportCount M e4)) := by
          have := hsum_ins e1 {e2, e3, e4}; have := hsum_ins e2 {e3, e4}; have := hsum_ins e3 {e4}
          simp only [Finset.sum_singleton] at *; omega
      _ ≤ 18 := by omega
  exact upper_of_empty_H0_small hq ha hM hempty hsing hsum18

private lemma mem_k14_of_zero : ∀ a b : Fin 5, a ≠ b → (a = 0 ∨ b = 0) →
    ({a, b} : Finset (Fin 5)) ∈ mkE2 [(0,1),(0,2),(0,3),(0,4)] := by decide

private lemma mem_k23_of_zero_one : ∀ a b : Fin 5, a ≠ b →
    ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → (a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) →
    ({a, b} : Finset (Fin 5)) ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] := by decide

private lemma k23_cov2 : ∀ x ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
    x = {0,2} ∨ x = {0,3} ∨ x = {0,4} ∨ x = {1,2} ∨ x = {1,3} ∨ x = {1,4} := k23_elts
private lemma k23_cov3 : ∀ x ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
    x = {0,3} ∨ x = {0,2} ∨ x = {0,4} ∨ x = {1,3} ∨ x = {1,2} ∨ x = {1,4} := by decide
private lemma k23_cov4 : ∀ x ∈ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
    x = {0,4} ∨ x = {0,2} ∨ x = {0,3} ∨ x = {1,4} ∨ x = {1,2} ∨ x = {1,3} := by decide

private lemma subset_four_of_k23 {E : Finset (Finset (Fin 5))}
    (hE : E ⊆ mkE2 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])
    {a b : Finset (Fin 5)} (ha : a ∉ E) (hb : b ∉ E) {e1 e2 e3 e4 : Finset (Fin 5)}
    (hcov : ∀ x ∈ mkE2 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
      x = e1 ∨ x = e2 ∨ x = e3 ∨ x = e4 ∨ x = a ∨ x = b) : E ⊆ {e1, e2, e3, e4} := fun e he ↦ by
  rcases hcov e (hE he) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  · exact False.elim (ha he)
  · exact False.elim (hb he)

private lemma upper_of_empty_H0_deg4 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    {u : Fin 5} (hu : 4 ≤ deg5 M u) : False := by
  classical
  let σ := Equiv.swap (0 : Fin 5) u; let M' := permMat M σ
  have hnotri' := permMat_notri hnotri σ
  have h0_nbrs : ∀ v : Fin 5, v ≠ 0 → ({0, v} : Finset (Fin 5)) ∈ edgeSet M' := by
    have hsub1 : (Finset.univ.filter fun w : Fin 5 ↦ w ≠ u ∧ {u, w} ∈ edgeSet M) ⊆
        Finset.univ.erase u :=
      fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
    have hu4 : 4 ≤ (Finset.univ.filter fun w : Fin 5 ↦ w ≠ u ∧ {u, w} ∈ edgeSet M).card := by
      dsimp only [deg5] at hu; convert hu
    have hcard_er : (Finset.univ.erase u).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have heq_er := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    intro v hv0
    have hv_mem : σ v ∈ Finset.univ.erase u := Finset.mem_erase.mpr
      ⟨fun h ↦ hv0 (σ.injective (h.trans (Equiv.swap_apply_left 0 u).symm)), Finset.mem_univ _⟩
    rw [← heq_er] at hv_mem
    rw [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton, Equiv.swap_apply_left]
    exact (Finset.mem_filter.mp hv_mem).2.2
  have hE2_eq : edgeSet M' = mkE2 [(0,1),(0,2),(0,3),(0,4)] := by
    ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (card_two_of_mem_edgeSet he)
      by_cases h0 : x = 0 ∨ y = 0
      · exact mem_k14_of_zero x y hxy h0
      · push Not at h0
        exact False.elim (hnotri' 0 x y (Ne.symm h0.1) (Ne.symm h0.2) hxy
          ⟨h0_nbrs x h0.1, h0_nbrs y h0.2, he⟩)
    · have hcases : ∀ x ∈ mkE2 [(0,1),(0,2),(0,3),(0,4)],
          x = {0, 1} ∨ x = {0, 2} ∨ x = {0, 3} ∨ x = {0, 4} := by decide
      rcases hcases e he with rfl | rfl | rfl | rfl <;> exact h0_nbrs _ (by decide)
  exact upper_of_k14 hq ha (permMat_mem_matClass hM σ) (permMat_empty hempty σ)
    (permMat_sing hsing σ) (permMat_zeroComp_empty hH0 σ) hE2_eq

private lemma upper_of_empty_H0_deg3 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    {u : Fin 5} (hu : deg5 M u = 3) : False := by
  classical
  have hdiff : ((Finset.univ.erase u) \
      Finset.univ.filter (fun w : Fin 5 ↦ w ≠ u ∧ {u, w} ∈ edgeSet M)).card = 1 := by
    have hsub : (Finset.univ.filter fun w : Fin 5 ↦ w ≠ u ∧ {u, w} ∈ edgeSet M) ⊆
        Finset.univ.erase u :=
      fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
    have hu3 : (Finset.univ.filter fun w : Fin 5 ↦ w ≠ u ∧ {u, w} ∈ edgeSet M).card = 3 := by
      dsimp only [deg5] at hu; convert hu
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
  rcases Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v) with ⟨hv_er, hv_not⟩
  have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
  have huv_not : ({u, v} : Finset (Fin 5)) ∉ edgeSet M := fun h ↦
    hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, h⟩)
  let σ₁ := pairPerm u v; let M₁ := permMat M σ₁
  have hM₁ := permMat_mem_matClass hM σ₁; have hempty₁ := permMat_empty hempty σ₁
  have hsing₁ := permMat_sing hsing σ₁; have hH0₁ := permMat_zeroComp_empty hH0 σ₁
  have hnotri₁ := permMat_notri hnotri σ₁
  have h01_not₁ : ({0, 1} : Finset (Fin 5)) ∉ edgeSet M₁ := by
    rw [mem_edgeSet_permMat, pairPerm_image_zero_one hvu.symm]; exact huv_not
  have h0_deg₁ : deg5 M₁ 0 = 3 := by
    rw [deg5, ← hu, deg5]
    refine Finset.card_bij (fun w _ ↦ σ₁ w) ?_ (fun _ _ _ _ h ↦ σ₁.injective h) ?_
    · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hw0, hwE⟩
      rw [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton,
        pairPerm_zero u v hvu.symm] at hwE
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        hw0 (σ₁.injective (h.trans (pairPerm_zero u v hvu.symm).symm)), hwE⟩
    · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwE⟩
      refine ⟨σ₁.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_, ?_⟩,
        σ₁.apply_symm_apply w⟩
      · have h' := congrArg σ₁ h
        rw [Equiv.apply_symm_apply, pairPerm_zero u v hvu.symm] at h'; exact hwu h'
      · rw [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton,
          pairPerm_zero u v hvu.symm, Equiv.apply_symm_apply]; exact hwE
  have h0_nbrs₁ : ({0, 2} : Finset (Fin 5)) ∈ edgeSet M₁ ∧
      ({0, 3} : Finset (Fin 5)) ∈ edgeSet M₁ ∧ ({0, 4} : Finset (Fin 5)) ∈ edgeSet M₁ := by
    have hsub : (Finset.univ.filter fun w : Fin 5 ↦ w ≠ 0 ∧ {0, w} ∈ edgeSet M₁) ⊆ {2, 3, 4} := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hw0, hwE⟩
      fin_cases w
      · exact False.elim (hw0 rfl)
      · exact False.elim (h01_not₁ hwE)
      all_goals (dsimp; decide)
    have hdeg0 : (Finset.univ.filter fun w : Fin 5 ↦ w ≠ 0 ∧ {0, w} ∈ edgeSet M₁).card = 3 := by
      dsimp only [deg5] at h0_deg₁; convert h0_deg₁
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(by decide : ({2, 3, 4} : Finset (Fin 5)).card = 3)]; omega)
    have hm (z : Fin 5) (hz : z ∈ ({2, 3, 4} : Finset (Fin 5))) :
        ({0, z} : Finset (Fin 5)) ∈ edgeSet M₁ := by
      rw [← heq] at hz; exact (Finset.mem_filter.mp hz).2.2
    exact ⟨hm 2 (by decide), hm 3 (by decide), hm 4 (by decide)⟩
  have hE2_sub₁ : edgeSet M₁ ⊆ mkE2 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] := by
    intro e he; obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (card_two_of_mem_edgeSet he)
    have h0n (z : Fin 5) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
        ({0, z} : Finset (Fin 5)) ∈ edgeSet M₁ := by
      fin_cases z
      · exact False.elim (hz0 rfl)
      · exact False.elim (hz1 rfl)
      · exact h0_nbrs₁.1
      · exact h0_nbrs₁.2.1
      · exact h0_nbrs₁.2.2
    by_cases hmem : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1
    · refine mem_k23_of_zero_one x y hxy ?_ hmem
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h01_not₁ he
      · exact h01_not₁ (by simpa [Finset.pair_comm] using he)
    · push Not at hmem; obtain ⟨hx0, hx1, hy0, hy1⟩ := hmem
      exact False.elim (hnotri₁ 0 x y (Ne.symm hx0) (Ne.symm hy0) hxy
        ⟨h0n x hx0 hx1, h0n y hy0 hy1, he⟩)
  by_cases h12 : ({1, 2} : Finset (Fin 5)) ∈ edgeSet M₁ <;>
  by_cases h13 : ({1, 3} : Finset (Fin 5)) ∈ edgeSet M₁ <;>
  by_cases h14 : ({1, 4} : Finset (Fin 5)) ∈ edgeSet M₁
  · refine upper_of_k23_full hq ha hM₁ hempty₁ hsing₁ hH0₁
      (Finset.ext fun e ↦ ⟨fun he ↦ hE2_sub₁ he, fun he ↦ ?_⟩)
    rcases k23_elts e he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact h0_nbrs₁.1 | exact h0_nbrs₁.2.1 | exact h0_nbrs₁.2.2 | assumption
  · exact upper_of_k23_minus_edge hq ha hM₁ hempty₁ hsing₁ hH0₁ hE2_sub₁
      h0_nbrs₁.1 h0_nbrs₁.2.1 h0_nbrs₁.2.2 4 (Or.inr (Or.inr rfl)) h14
      (fun _ ↦ h12) (fun _ ↦ h13) (fun h ↦ False.elim (h rfl))
  · exact upper_of_k23_minus_edge hq ha hM₁ hempty₁ hsing₁ hH0₁ hE2_sub₁
      h0_nbrs₁.1 h0_nbrs₁.2.1 h0_nbrs₁.2.2 3 (Or.inr (Or.inl rfl)) h13
      (fun _ ↦ h12) (fun h ↦ False.elim (h rfl)) (fun _ ↦ h14)
  · exact upper_of_four_edges_star hq ha hM₁ hempty₁ hsing₁ hH0₁
      h0_nbrs₁.1 h0_nbrs₁.2.1 h0_nbrs₁.2.2 h12 (by decide) (by decide)
      (subset_four_of_k23 hE2_sub₁ h13 h14 k23_cov2)
  · exact upper_of_k23_minus_edge hq ha hM₁ hempty₁ hsing₁ hH0₁ hE2_sub₁
      h0_nbrs₁.1 h0_nbrs₁.2.1 h0_nbrs₁.2.2 2 (Or.inl rfl) h12
      (fun h ↦ False.elim (h rfl)) (fun _ ↦ h13) (fun _ ↦ h14)
  · exact upper_of_four_edges_star hq ha hM₁ hempty₁ hsing₁ hH0₁
      h0_nbrs₁.2.1 h0_nbrs₁.1 h0_nbrs₁.2.2 h13 (by decide) (by decide)
      (subset_four_of_k23 hE2_sub₁ h12 h14 k23_cov3)
  · exact upper_of_four_edges_star hq ha hM₁ hempty₁ hsing₁ hH0₁
      h0_nbrs₁.2.2 h0_nbrs₁.1 h0_nbrs₁.2.1 h14 (by decide) (by decide)
      (subset_four_of_k23 hE2_sub₁ h12 h13 k23_cov4)
  · have hE2_sub3 : edgeSet M₁ ⊆ mkE2 [(0,2),(0,3),(0,4)] := fun e he ↦ by
      rcases k23_elts e (hE2_sub₁ he) with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exact False.elim (h12 he)
      · exact False.elim (h13 he)
      · exact False.elim (h14 he)
    exact upper_of_empty_H0_small hq ha hM₁ hempty₁ hsing₁ <|
      (Finset.sum_le_sum fun e he ↦ supportCount_le_six_of_empty_H0 (by omega) hM₁ hH0₁ he).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            exact (Nat.mul_le_mul_left 6 (Finset.card_le_card hE2_sub3)).trans (by decide))

private lemma upper_of_empty_H0 {q a : ℕ} (hq : 43 ≤ q) (ha : (9 * q) / 5 + 1 ≤ a)
    {M : Fin 5 → Fin q → Fin a} (hM : M ∈ MatClass 5 q Finset.univ)
    (hempty : supportCount M ∅ = 0) (hsing : ∀ i : Fin 5, supportCount M {i} = 0)
    (hH0 : zeroCompSet M = ∅)
    (hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M))
    (hnoC5 : ∀ a0 a1 a2 a3 a4 : Fin 5, [a0, a1, a2, a3, a4].Nodup →
      ¬ ({a0, a1} ∈ edgeSet M ∧ {a1, a2} ∈ edgeSet M ∧ {a2, a3} ∈ edgeSet M ∧
         {a3, a4} ∈ edgeSet M ∧ {a4, a0} ∈ edgeSet M)) : False := by
  classical
  by_cases h4 : ∃ u : Fin 5, 4 ≤ deg5 M u
  · obtain ⟨_, hu⟩ := h4; exact upper_of_empty_H0_deg4 hq ha hM hempty hsing hH0 hnotri hu
  · by_cases h3 : ∃ u : Fin 5, deg5 M u = 3
    · obtain ⟨_, hu⟩ := h3; exact upper_of_empty_H0_deg3 hq ha hM hempty hsing hH0 hnotri hu
    · push Not at h4 h3
      exact upper_of_empty_H0_maxDeg_le_two hq ha hM hempty hsing hH0 hnotri hnoC5
        (fun u ↦ by have := h4 u; have := h3 u; omega)

private noncomputable def perm5 (a0 a1 a2 a3 a4 : Fin 5) (hnd : [a0, a1, a2, a3, a4].Nodup) :
    Equiv.Perm (Fin 5) :=
  let f : Fin 5 → Fin 5 := ![a0, a1, a2, a3, a4]
  have hget : ∀ i : Fin 5, f i = [a0, a1, a2, a3, a4][i.1] := fun i ↦ by fin_cases i <;> rfl
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij ↦ Fin.ext <| (hnd.getElem_inj_iff).mp (by rw [← hget i, ← hget j, hij]), rfl⟩)

private theorem theorem_known_part4_upper {q : ℕ} (hq : 43 ≤ q) :
    achrCompleteProd 5 q ≤ (9 * q) / 5 := by
  classical
  set a := achrCompleteProd 5 q; by_contra hlt
  have ha : (9 * q) / 5 + 1 ≤ a := by omega
  have h5q : 5 + q ≤ a := by
    have hdiv := Nat.div_add_mod (9 * q) 5
    have hmod := Nat.mod_lt (9 * q) (by decide : 0 < 5); omega
  obtain ⟨M, hM⟩ := exists_matClass_of_achrCompleteProd (p := 5) (q := q) (by omega) (by omega)
  change M ∈ MatClass 5 q (Finset.univ : Finset (Fin a)) at hM
  have hempty : supportCount M ∅ = 0 := supportCount_empty (by omega) (by omega) hM
  have hsing : ∀ i : Fin 5, supportCount M {i} = 0 :=
    fun i ↦ supportCount_singleton_eq_zero (by omega) (by omega) h5q hM i
  by_cases htri : ∃ u v w : Fin 5, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M)
  · obtain ⟨u, v, w, huv, huw, hvw, h1, h2, h3⟩ := htri
    let σ := triplePerm u v w; obtain ⟨p0, p1, p2⟩ := triplePerm_apply huv huw hvw
    exact upper_of_triangle_012 hq ha (permMat_mem_matClass hM σ)
      (permMat_empty hempty σ) (permMat_sing hsing σ)
      (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton, p0, p1])
      (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton, p0, p2])
      (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton, p1, p2])
  · have hnotri : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
        ¬ ({u, v} ∈ edgeSet M ∧ {u, w} ∈ edgeSet M ∧ {v, w} ∈ edgeSet M) :=
      fun u v w huv huw hvw h ↦ htri ⟨u, v, w, huv, huw, hvw, h⟩
    by_cases hc5 : ∃ a0 a1 a2 a3 a4 : Fin 5, [a0, a1, a2, a3, a4].Nodup ∧
        ({a0, a1} ∈ edgeSet M ∧ {a1, a2} ∈ edgeSet M ∧ {a2, a3} ∈ edgeSet M ∧
         {a3, a4} ∈ edgeSet M ∧ {a4, a0} ∈ edgeSet M)
    · obtain ⟨a0, a1, a2, a3, a4, hnd, e1, e2, e3, e4, e5⟩ := hc5
      let σ := perm5 a0 a1 a2 a3 a4 hnd
      exact upper_of_c5_canonical hq ha (permMat_mem_matClass hM σ)
        (permMat_empty hempty σ) (permMat_sing hsing σ) (permMat_notri hnotri σ)
        (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton])
        (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton])
        (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton])
        (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton])
        (by rwa [mem_edgeSet_permMat, Finset.image_insert, Finset.image_singleton])
    · have hnoC5 : ∀ a0 a1 a2 a3 a4 : Fin 5, [a0, a1, a2, a3, a4].Nodup →
          ¬ ({a0, a1} ∈ edgeSet M ∧ {a1, a2} ∈ edgeSet M ∧ {a2, a3} ∈ edgeSet M ∧
             {a3, a4} ∈ edgeSet M ∧ {a4, a0} ∈ edgeSet M) :=
        fun a0 a1 a2 a3 a4 hnd h ↦ hc5 ⟨a0, a1, a2, a3, a4, hnd, h⟩
      by_cases hH0 : (zeroCompSet M).Nonempty
      · obtain ⟨e₀, he₀⟩ := hH0
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
          (card_two_of_mem_edgeSet (Finset.mem_filter.mp he₀).1)
        let σ := pairPerm u v
        exact orbit_H0_01 hq ha (permMat_mem_matClass hM σ)
          (permMat_empty hempty σ) (permMat_sing hsing σ) (permMat_notri hnotri σ)
          (by rwa [mem_zeroCompSet_permMat, pairPerm_image_zero_one huv])
      · rw [Finset.not_nonempty_iff_eq_empty] at hH0
        exact upper_of_empty_H0 hq ha hM hempty hsing hH0 hnotri hnoC5

/-- For `43 ≤ q`, `achrCompleteProd 5 q = (9 * q) / 5`. -/
theorem theorem_known_part4 {q : ℕ} (hq : 43 ≤ q) : achrCompleteProd 5 q = (9 * q) / 5 :=
  le_antisymm (theorem_known_part4_upper hq) (theorem_known_part4_lower hq)

end Papers.arxiv_2207_01023
