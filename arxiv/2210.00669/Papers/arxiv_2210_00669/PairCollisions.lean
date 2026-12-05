module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Papers.arxiv_2210_00669.Defs

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring

/-!
# Pair Collision Counts in $\mathrm{Dih}(\mathbb{Z}_n^2)$ and $\mathrm{Dih}(\mathbb{Z}_{n^2})$

This module formalizes Section 3.2 and Appendix B of *Sum and Difference Sets in Generalized
Dihedral Groups* (`arXiv:2210.00669`), comparing the pair-collision counts of
$\mathrm{Dih}(\mathbb{Z}_n^2)$ and $\mathrm{Dih}(\mathbb{Z}_{n^2})$ under standard Lean axioms.

## Main declarations

1. **Pair counts and collision totals**: `pairDiffCountTwo`, `pairDiffCountSquare`,
   `unorderedPairSumCountTwo`, `unorderedPairSumCountSquare`, `totalCollisionCountTwo`, and
   `totalCollisionCountSquare`, together with their definitional unfolding lemmas.
2. **Pair difference counts** (`pairdiff`): `pairDiffCountTwo_eq` and `pairDiffCountSquare_eq`.
3. **Unordered pair sum counts** (`pairsumtwo`, `pairsumsquare`): exact parity-dependent formulas
   `unorderedPairSumCountTwo_of_odd`, `unorderedPairSumCountTwo_of_even_odd`,
   `unorderedPairSumCountTwo_of_even_even`, `unorderedPairSumCountSquare_of_odd`,
   `unorderedPairSumCountSquare_of_even_odd`, and `unorderedPairSumCountSquare_of_even_even`.
4. **Appendix B 8-case dihedral reduction**: `dihedralTwo_cases_iff` and
   `dihedralSquare_cases_iff` reducing rotation/reflection sums and differences in
   `GeneralizedDihedral (Multiplicative (ZMod n × ZMod n))` and
   `GeneralizedDihedral (Multiplicative (ZMod (n ^ 2)))`.
5. **Equality and strict comparison of collision totals** (`eqnumcollisions`): explicit formulas
   for odd and even `n`, the exact gap `n ^ 2 / 2` for even `n`, and
   `totalCollisionCountTwo_eq_totalCollisionCountSquare_iff`.
-/

public section

namespace Papers.arxiv_2210_00669

open scoped Finset

/-! ### 1. Definitions -/

section Definitions

/-- Number of ordered pairs `(a, b)` in `(ZMod n × ZMod n)²` with `a - b = z`. -/
def pairDiffCountTwo (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) : ℕ :=
  #(Finset.univ.filter fun p : (ZMod n × ZMod n) × (ZMod n × ZMod n) ↦ p.1 - p.2 = z)

/-- Definitional unfolding of `pairDiffCountTwo`. -/
theorem pairDiffCountTwo_def (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    pairDiffCountTwo n z =
      #(Finset.univ.filter fun p : (ZMod n × ZMod n) × (ZMod n × ZMod n) ↦ p.1 - p.2 = z) := by
  rfl

/-- Number of ordered pairs `(a, b)` in `(ZMod (n ^ 2))²` with `a - b = z`. -/
def pairDiffCountSquare (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) : ℕ :=
  #(Finset.univ.filter fun p : ZMod (n ^ 2) × ZMod (n ^ 2) ↦ p.1 - p.2 = z)

/-- Definitional unfolding of `pairDiffCountSquare`. -/
theorem pairDiffCountSquare_def (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) :
    pairDiffCountSquare n z =
      #(Finset.univ.filter fun p : ZMod (n ^ 2) × ZMod (n ^ 2) ↦ p.1 - p.2 = z) := by
  rfl

/-- Number of unordered pairs `{a, b}` in `ZMod n × ZMod n` with `a + b = z`. -/
def unorderedPairSumCountTwo (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) : ℕ :=
  #(Finset.univ.filter fun s : Sym2 (ZMod n × ZMod n) ↦
    Sym2.lift ⟨(· + ·), add_comm⟩ s = z)

/-- Definitional unfolding of `unorderedPairSumCountTwo`. -/
theorem unorderedPairSumCountTwo_def (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    unorderedPairSumCountTwo n z =
      #(Finset.univ.filter fun s : Sym2 (ZMod n × ZMod n) ↦
        Sym2.lift ⟨(· + ·), add_comm⟩ s = z) := by
  rfl

/-- Number of unordered pairs `{a, b}` in `ZMod (n ^ 2)` with `a + b = z`. -/
def unorderedPairSumCountSquare (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) : ℕ :=
  #(Finset.univ.filter fun s : Sym2 (ZMod (n ^ 2)) ↦
    Sym2.lift ⟨(· + ·), add_comm⟩ s = z)

/-- Definitional unfolding of `unorderedPairSumCountSquare`. -/
theorem unorderedPairSumCountSquare_def (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) :
    unorderedPairSumCountSquare n z =
      #(Finset.univ.filter fun s : Sym2 (ZMod (n ^ 2)) ↦
        Sym2.lift ⟨(· + ·), add_comm⟩ s = z) := by
  rfl

/-- Total number of pair collisions (sum-sum, sum-difference, difference-difference) in
`ZMod n × ZMod n`. -/
def totalCollisionCountTwo (n : ℕ) [NeZero n] : ℕ :=
  ∑ z : ZMod n × ZMod n,
    (unorderedPairSumCountTwo n z ^ 2 +
      unorderedPairSumCountTwo n z * pairDiffCountTwo n z +
      pairDiffCountTwo n z ^ 2)

/-- Definitional unfolding of `totalCollisionCountTwo`. -/
theorem totalCollisionCountTwo_def (n : ℕ) [NeZero n] :
    totalCollisionCountTwo n =
      ∑ z : ZMod n × ZMod n,
        (unorderedPairSumCountTwo n z ^ 2 +
          unorderedPairSumCountTwo n z * pairDiffCountTwo n z +
          pairDiffCountTwo n z ^ 2) := by
  rfl

/-- Total number of pair collisions (sum-sum, sum-difference, difference-difference) in
`ZMod (n ^ 2)`. -/
def totalCollisionCountSquare (n : ℕ) [NeZero n] : ℕ :=
  ∑ z : ZMod (n ^ 2),
    (unorderedPairSumCountSquare n z ^ 2 +
      unorderedPairSumCountSquare n z * pairDiffCountSquare n z +
      pairDiffCountSquare n z ^ 2)

/-- Definitional unfolding of `totalCollisionCountSquare`. -/
theorem totalCollisionCountSquare_def (n : ℕ) [NeZero n] :
    totalCollisionCountSquare n =
      ∑ z : ZMod (n ^ 2),
        (unorderedPairSumCountSquare n z ^ 2 +
          unorderedPairSumCountSquare n z * pairDiffCountSquare n z +
          pairDiffCountSquare n z ^ 2) := by
  rfl

end Definitions

/-! ### 2. Pair Difference Counts (`pairdiff`) -/

section PairDiff

private theorem card_filter_sub_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (z : A) :
    #(Finset.univ.filter fun p : A × A ↦ p.1 - p.2 = z) = Fintype.card A := by
  refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro p hp q hq h2
    rw [Finset.mem_filter] at hp hq
    exact Prod.ext (by rw [eq_add_of_sub_eq hp.2, eq_add_of_sub_eq hq.2, h2]) h2
  · intro b _
    exact ⟨(z + b, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩

/-- Lemma `pairdiff` (for `ZMod n × ZMod n`): there are `n ^ 2` pairs `(a, b)` with
`a - b = z`. -/
@[simp, grind =]
theorem pairDiffCountTwo_eq (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    pairDiffCountTwo n z = n ^ 2 := by
  rw [pairDiffCountTwo_def, card_filter_sub_eq, Fintype.card_prod, ZMod.card, sq]

/-- Lemma `pairdiff` (for `ZMod (n ^ 2)`): there are `n ^ 2` pairs `(a, b)` with
`a - b = z`. -/
@[simp, grind =]
theorem pairDiffCountSquare_eq (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) :
    pairDiffCountSquare n z = n ^ 2 := by
  rw [pairDiffCountSquare_def, card_filter_sub_eq, ZMod.card]

end PairDiff

/-! ### 3. Unordered Pair Sum Counts (`pairsumtwo`, `pairsumsquare`) -/

section PairSum

private theorem two_mul_card_sym2_add_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (z : A) :
    2 * #(Finset.univ.filter fun s : Sym2 A ↦ Sym2.lift ⟨(· + ·), add_comm⟩ s = z) =
      Fintype.card A + #(Finset.univ.filter fun u : A ↦ u + u = z) := by
  let S : Finset (Sym2 A) :=
    Finset.univ.filter fun s : Sym2 A ↦ Sym2.lift ⟨(· + ·), add_comm⟩ s = z
  let P : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.1 + p.2 = z
  let D : Finset A := Finset.univ.filter fun u : A ↦ u + u = z
  have hP : #P = Fintype.card A := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p hp q hq h1
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext h1 (by rw [eq_sub_of_add_eq' hp.2, eq_sub_of_add_eq' hq.2, h1])
    · intro a _
      exact ⟨(a, z - a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel a z⟩, rfl⟩
  have hS_split : #S = #(S.filter fun s ↦ s.IsDiag) + #(S.filter fun s ↦ ¬ s.IsDiag) :=
    (Finset.card_filter_add_card_filter_not (s := S) fun s ↦ s.IsDiag).symm
  have hP_split : #P = #(P.filter fun p ↦ p.1 = p.2) + #(P.filter fun p ↦ p.1 ≠ p.2) :=
    (Finset.card_filter_add_card_filter_not (s := P) fun p ↦ p.1 = p.2).symm
  have hS_diag : #(S.filter fun s ↦ s.IsDiag) = #D := by
    refine Finset.card_bij (fun s hs ↦ s.diagElem (Finset.mem_filter.mp hs).2) ?_ ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hS := Finset.mem_filter.mp hs'.1
      rw [← Sym2.diag_diagElem hs'.2, Sym2.diag, Sym2.lift_mk] at hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩
    · intro s₁ hs₁ s₂ hs₂ h
      rw [← Sym2.diag_diagElem (Finset.mem_filter.mp hs₁).2,
        ← Sym2.diag_diagElem (Finset.mem_filter.mp hs₂).2, h]
    · intro u hu
      refine ⟨s(u, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
        rfl⟩
      · simp [Sym2.lift_mk, (Finset.mem_filter.mp hu).2]
      · exact Sym2.mk_isDiag_iff.mpr rfl
  have hP_diag : #(P.filter fun p ↦ p.1 = p.2) = #D := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpP := (Finset.mem_filter.mp hp'.1).2
      rw [← hp'.2] at hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpP⟩
    · intro p hp q hq h1
      exact Prod.ext h1 (by rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hq).2, h1])
    · intro u hu
      exact ⟨(u, u), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
  have hP_off :
      #(P.filter fun p ↦ p.1 ≠ p.2) = 2 * #(S.filter fun s ↦ ¬ s.IsDiag) := by
    have hfib :
        #(P.filter fun p ↦ p.1 ≠ p.2) =
          ∑ s ∈ S.filter (fun s ↦ ¬ s.IsDiag),
            #((P.filter fun p ↦ p.1 ≠ p.2).filter fun p ↦ s(p.1, p.2) = s) := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [Sym2.lift_mk, (Finset.mem_filter.mp hp'.1).2]
      · exact mt Sym2.mk_isDiag_iff.mp hp'.2
    rw [hfib]
    have htwo :
        ∀ s ∈ S.filter (fun s ↦ ¬ s.IsDiag),
          #((P.filter fun p ↦ p.1 ≠ p.2).filter fun p ↦ s(p.1, p.2) = s) = 2 := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsS := (Finset.mem_filter.mp hs'.1).2
      induction s using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hs'.2
        have hab : a + b = z := by simpa [Sym2.lift_mk] using hsS
        have hfilt :
            ((P.filter fun p ↦ p.1 ≠ p.2).filter fun p ↦ s(p.1, p.2) = s(a, b)) =
              {(a, b), (b, a)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, P]
          constructor
          · rintro ⟨⟨_, _⟩, hmk⟩
            rw [Sym2.eq_iff] at hmk
            rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨hab, hne⟩, rfl⟩
            · exact ⟨⟨by rw [add_comm]; exact hab, hne.symm⟩, Sym2.eq_swap⟩
        rw [hfilt, Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * #S = Fintype.card A + #D
  calc
    2 * #S = 2 * #(S.filter fun s ↦ s.IsDiag) + 2 * #(S.filter fun s ↦ ¬ s.IsDiag) := by
          rw [hS_split, mul_add]
    _ = #D + (#D + #(P.filter fun p ↦ p.1 ≠ p.2)) := by rw [hS_diag, hP_off]; ring
    _ = #D + #P := by rw [← hP_diag, ← hP_split]
    _ = Fintype.card A + #D := by rw [hP, add_comm]

private theorem card_sym2_add_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (z : A) :
    #(Finset.univ.filter fun s : Sym2 A ↦ Sym2.lift ⟨(· + ·), add_comm⟩ s = z) =
      (Fintype.card A + #(Finset.univ.filter fun u : A ↦ u + u = z)) / 2 := by
  have h := two_mul_card_sym2_add_eq z
  omega

private theorem card_zmod_double_eq_of_odd (m : ℕ) [NeZero m] (hm : Odd m) (w : ZMod m) :
    #(Finset.univ.filter fun a : ZMod m ↦ a + a = w) = 1 := by
  let c : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m)
  have hc2 : (2 : ZMod m) * c = 1 := by
    have hm2 : 2 * ((m + 1) / 2) = m + 1 := by
      rcases hm with ⟨k, rfl⟩
      omega
    calc
      (2 : ZMod m) * c = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
      _ = ((m + 1 : ℕ) : ZMod m) := by rw [hm2]
      _ = 1 := by push_cast; simp
  have hset : (Finset.univ.filter fun a : ZMod m ↦ a + a = w) = {c * w} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      have h2a : (2 : ZMod m) * a = w := by rw [two_mul]; exact ha
      calc
        a = ((2 : ZMod m) * c) * a := by rw [hc2, one_mul]
        _ = c * ((2 : ZMod m) * a) := by ring
        _ = c * w := by rw [h2a]
    · rintro rfl
      calc
        c * w + c * w = ((2 : ZMod m) * c) * w := by ring
        _ = 1 * w := by rw [hc2]
        _ = w := one_mul w
  rw [hset, Finset.card_singleton]

private theorem card_zmod_double_eq_zero_of_even_odd (m : ℕ) [NeZero m] (hm : Even m)
    {w : ZMod m} (hw : Odd w.val) :
    #(Finset.univ.filter fun a : ZMod m ↦ a + a = w) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  have hval : (a + a).val = w.val := congrArg ZMod.val ha
  rw [ZMod.val_add] at hval
  have ha_lt : a.val < m := ZMod.val_lt a
  rcases hm with ⟨k, hk⟩
  rcases hw with ⟨t, ht⟩
  by_cases hsum : a.val + a.val < m
  · rw [Nat.mod_eq_of_lt hsum] at hval
    omega
  · have hsub : a.val + a.val - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hval
    omega

private theorem card_zmod_double_eq_two_of_even_even (m : ℕ) [NeZero m] (hm : Even m)
    {w : ZMod m} (hw : Even w.val) :
    #(Finset.univ.filter fun a : ZMod m ↦ a + a = w) = 2 := by
  rcases hm with ⟨k, hk⟩
  rcases hw with ⟨t, ht⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : w.val < m := ZMod.val_lt w
  have ht_lt : t < m := by omega
  have htk_lt : t + k < m := by omega
  let a₁ : ZMod m := (t : ZMod m)
  let a₂ : ZMod m := ((t + k : ℕ) : ZMod m)
  have hne : a₁ ≠ a₂ := by
    intro heq
    have hval := congrArg ZMod.val heq
    dsimp [a₁, a₂] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt,
      Nat.mod_eq_of_lt htk_lt] at hval
    omega
  have ha₁ : a₁ + a₁ = w := by
    apply ZMod.val_injective
    dsimp [a₁]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt,
      Nat.mod_eq_of_lt (by omega : t + t < m)]
    omega
  have ha₂ : a₂ + a₂ = w := by
    apply ZMod.val_injective
    dsimp [a₂]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt htk_lt]
    have heq : t + k + (t + k) = m + w.val := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have hset : (Finset.univ.filter fun a : ZMod m ↦ a + a = w) = {a₁, a₂} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ha
      have hval : (a + a).val = w.val := congrArg ZMod.val ha
      rw [ZMod.val_add] at hval
      have ha_lt : a.val < m := ZMod.val_lt a
      by_cases hsum : a.val + a.val < m
      · rw [Nat.mod_eq_of_lt hsum] at hval
        left
        apply ZMod.val_injective
        dsimp [a₁]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
        omega
      · have hsub : a.val + a.val - m < m := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hval
        right
        apply ZMod.val_injective
        dsimp [a₂]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt htk_lt]
        omega
    · rintro (rfl | rfl)
      · exact ha₁
      · exact ha₂
  rw [hset, Finset.card_pair hne]

private theorem card_zmod_prod_double (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    #(Finset.univ.filter fun u : ZMod n × ZMod n ↦ u + u = z) =
      #(Finset.univ.filter fun a : ZMod n ↦ a + a = z.1) *
        #(Finset.univ.filter fun b : ZMod n ↦ b + b = z.2) := by
  have hset :
      (Finset.univ.filter fun u : ZMod n × ZMod n ↦ u + u = z) =
        (Finset.univ.filter fun a : ZMod n ↦ a + a = z.1) ×ˢ
          (Finset.univ.filter fun b : ZMod n ↦ b + b = z.2) := by
    ext u
    simp [Prod.ext_iff]
  rw [hset, Finset.card_product]

/-- Lemma `pairsumtwo` (odd `n`): `unorderedPairSumCountTwo n z = (n ^ 2 + 1) / 2`. -/
theorem unorderedPairSumCountTwo_of_odd (n : ℕ) [NeZero n] (hn : Odd n)
    (z : ZMod n × ZMod n) :
    unorderedPairSumCountTwo n z = (n ^ 2 + 1) / 2 := by
  rw [unorderedPairSumCountTwo_def, card_sym2_add_eq, Fintype.card_prod, ZMod.card, sq,
    card_zmod_prod_double, card_zmod_double_eq_of_odd n hn z.1,
    card_zmod_double_eq_of_odd n hn z.2, mul_one]

/-- Lemma `pairsumtwo` (even `n`, at least one coordinate odd):
`unorderedPairSumCountTwo n z = n ^ 2 / 2`. -/
theorem unorderedPairSumCountTwo_of_even_odd (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod n × ZMod n} (hz : Odd z.1.val ∨ Odd z.2.val) :
    unorderedPairSumCountTwo n z = n ^ 2 / 2 := by
  rw [unorderedPairSumCountTwo_def, card_sym2_add_eq, Fintype.card_prod, ZMod.card, sq,
    card_zmod_prod_double]
  rcases hz with h1 | h2
  · rw [card_zmod_double_eq_zero_of_even_odd n hn h1, zero_mul, add_zero]
  · rw [card_zmod_double_eq_zero_of_even_odd n hn h2, mul_zero, add_zero]

/-- Lemma `pairsumtwo` (even `n`, both coordinates even):
`unorderedPairSumCountTwo n z = (n ^ 2 + 4) / 2`. -/
theorem unorderedPairSumCountTwo_of_even_even (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod n × ZMod n} (h1 : Even z.1.val) (h2 : Even z.2.val) :
    unorderedPairSumCountTwo n z = (n ^ 2 + 4) / 2 := by
  rw [unorderedPairSumCountTwo_def, card_sym2_add_eq, Fintype.card_prod, ZMod.card, sq,
    card_zmod_prod_double, card_zmod_double_eq_two_of_even_even n hn h1,
    card_zmod_double_eq_two_of_even_even n hn h2]

/-- Base-`n` representation `z = x * n + y` in `ZMod (n ^ 2)` with `x = z.val / n` and
`y = z.val % n`. -/
theorem zmod_sq_eq_decomp (n : ℕ) [NeZero n] (z : ZMod (n ^ 2)) :
    z = ((z.val / n : ℕ) : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) +
      ((z.val % n : ℕ) : ZMod (n ^ 2)) := by
  have hdiv := Nat.div_add_mod z.val n
  calc
    z = (z.val : ZMod (n ^ 2)) := (ZMod.natCast_zmod_val z).symm
    _ = ((n * (z.val / n) + z.val % n : ℕ) : ZMod (n ^ 2)) := by rw [hdiv]
    _ = ((z.val / n : ℕ) : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) +
          ((z.val % n : ℕ) : ZMod (n ^ 2)) := by push_cast; ring

/-- When `n` is even, parity of `z.val` in `ZMod (n ^ 2)` coincides with parity of
`z.val % n`. -/
theorem even_val_iff_even_mod_of_even {n : ℕ} (hn : Even n) (z : ZMod (n ^ 2)) :
    Even z.val ↔ Even (z.val % n) := by
  rcases hn with ⟨k, rfl⟩
  have hdiv := Nat.div_add_mod z.val (k + k)
  have h2 : (k + k) * (z.val / (k + k)) = 2 * (k * (z.val / (k + k))) := by ring
  rw [h2] at hdiv
  constructor <;> rintro ⟨t, ht⟩
  · refine ⟨t - k * (z.val / (k + k)), ?_⟩
    omega
  · refine ⟨t + k * (z.val / (k + k)), ?_⟩
    omega

private theorem odd_val_iff_odd_mod_of_even {n : ℕ} (hn : Even n) (z : ZMod (n ^ 2)) :
    Odd z.val ↔ Odd (z.val % n) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_val_iff_even_mod_of_even hn]

/-- Lemma `pairsumsquare` (odd `n`): `unorderedPairSumCountSquare n z = (n ^ 2 + 1) / 2`. -/
theorem unorderedPairSumCountSquare_of_odd (n : ℕ) [NeZero n] (hn : Odd n)
    (z : ZMod (n ^ 2)) :
    unorderedPairSumCountSquare n z = (n ^ 2 + 1) / 2 := by
  have hsq : Odd (n ^ 2) := hn.pow
  rw [unorderedPairSumCountSquare_def, card_sym2_add_eq, ZMod.card,
    card_zmod_double_eq_of_odd (n ^ 2) hsq z]

/-- Lemma `pairsumsquare` (even `n`, odd `z.val`):
`unorderedPairSumCountSquare n z = n ^ 2 / 2`. -/
theorem unorderedPairSumCountSquare_of_even_odd (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod (n ^ 2)} (hz : Odd z.val) :
    unorderedPairSumCountSquare n z = n ^ 2 / 2 := by
  have hsq : Even (n ^ 2) := Nat.even_pow.mpr ⟨hn, by decide⟩
  rw [unorderedPairSumCountSquare_def, card_sym2_add_eq, ZMod.card,
    card_zmod_double_eq_zero_of_even_odd (n ^ 2) hsq hz, add_zero]

/-- Lemma `pairsumsquare` (even `n`, odd `z.val % n`, matching `y` odd in `xn + y`):
`unorderedPairSumCountSquare n z = n ^ 2 / 2`. -/
theorem unorderedPairSumCountSquare_of_even_odd_mod (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod (n ^ 2)} (hy : Odd (z.val % n)) :
    unorderedPairSumCountSquare n z = n ^ 2 / 2 :=
  unorderedPairSumCountSquare_of_even_odd n hn ((odd_val_iff_odd_mod_of_even hn z).mpr hy)

/-- Lemma `pairsumsquare` (even `n`, even `z.val`):
`unorderedPairSumCountSquare n z = (n ^ 2 + 2) / 2`. -/
theorem unorderedPairSumCountSquare_of_even_even (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod (n ^ 2)} (hz : Even z.val) :
    unorderedPairSumCountSquare n z = (n ^ 2 + 2) / 2 := by
  have hsq : Even (n ^ 2) := Nat.even_pow.mpr ⟨hn, by decide⟩
  rw [unorderedPairSumCountSquare_def, card_sym2_add_eq, ZMod.card,
    card_zmod_double_eq_two_of_even_even (n ^ 2) hsq hz]

/-- Lemma `pairsumsquare` (even `n`, even `z.val % n`, matching `y` even in `xn + y`):
`unorderedPairSumCountSquare n z = (n ^ 2 + 2) / 2`. -/
theorem unorderedPairSumCountSquare_of_even_even_mod (n : ℕ) [NeZero n] (hn : Even n)
    {z : ZMod (n ^ 2)} (hy : Even (z.val % n)) :
    unorderedPairSumCountSquare n z = (n ^ 2 + 2) / 2 :=
  unorderedPairSumCountSquare_of_even_even n hn ((even_val_iff_even_mod_of_even hn z).mpr hy)

end PairSum

/-! ### 4. Appendix B Dihedral 8-Case Reduction -/

section DihedralReduction

open GeneralizedDihedral (rot refl)
open Multiplicative (ofAdd)

private theorem genDih_rot_div_rot {A : Type*} [AddCommGroup A] (a b : A) :
    rot (ofAdd a) / rot (ofAdd b) = rot (ofAdd (a - b)) := by
  rw [div_eq_mul_inv, GeneralizedDihedral.rot_inv, GeneralizedDihedral.rot_mul_rot,
    ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

private theorem genDih_refl_div_refl {A : Type*} [AddCommGroup A] (a b : A) :
    refl (ofAdd a) / refl (ofAdd b) = rot (ofAdd (a - b)) := by
  rw [div_eq_mul_inv, GeneralizedDihedral.inv_refl, GeneralizedDihedral.refl_mul_refl,
    ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

private theorem genDih_rot_mul_rot {A : Type*} [AddCommGroup A] (a b : A) :
    rot (ofAdd a) * rot (ofAdd b) = rot (ofAdd (a + b)) := by
  rw [GeneralizedDihedral.rot_mul_rot, ← ofAdd_add]

private theorem genDih_refl_mul_refl {A : Type*} [AddCommGroup A] (a b : A) :
    refl (ofAdd a) * refl (ofAdd b) = rot (ofAdd (a - b)) := by
  rw [GeneralizedDihedral.refl_mul_refl, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

private theorem genDih_refl_div_rot {A : Type*} [AddCommGroup A] (a b : A) :
    refl (ofAdd a) / rot (ofAdd b) = refl (ofAdd (a + b)) := by
  rw [div_eq_mul_inv, GeneralizedDihedral.rot_inv, GeneralizedDihedral.refl_mul_rot, inv_inv,
    ← ofAdd_add]

private theorem genDih_rot_div_refl {A : Type*} [AddCommGroup A] (a b : A) :
    rot (ofAdd a) / refl (ofAdd b) = refl (ofAdd (a + b)) := by
  rw [div_eq_mul_inv, GeneralizedDihedral.inv_refl, GeneralizedDihedral.rot_mul_refl, ← ofAdd_add]

private theorem genDih_refl_mul_rot {A : Type*} [AddCommGroup A] (a b : A) :
    refl (ofAdd a) * rot (ofAdd b) = refl (ofAdd (a - b)) := by
  rw [GeneralizedDihedral.refl_mul_rot, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

private theorem genDih_rot_mul_refl {A : Type*} [AddCommGroup A] (a b : A) :
    rot (ofAdd a) * refl (ofAdd b) = refl (ofAdd (a + b)) := by
  rw [GeneralizedDihedral.rot_mul_refl, ← ofAdd_add]

private theorem genDih_cases_iff {A : Type*} [AddCommGroup A] (a b z : A) :
    (rot (ofAdd a) / rot (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * rot (ofAdd b) = rot (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / rot (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (rot (ofAdd a) / refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * rot (ofAdd b) = refl (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) := by
  simp only [genDih_rot_div_rot, genDih_refl_div_refl, genDih_rot_mul_rot, genDih_refl_mul_refl,
    genDih_refl_div_rot, genDih_rot_div_refl, genDih_refl_mul_rot, genDih_rot_mul_refl,
    GeneralizedDihedral.rot_inj, GeneralizedDihedral.refl_inj, Equiv.apply_eq_iff_eq, iff_self,
    and_self]

/-- Appendix B, Cases 1.1.1-2.2.2 in `GeneralizedDihedral (Multiplicative (ZMod n × ZMod n))`:
equivalence of each rotation/reflection product or quotient with the target equation in
`ZMod n × ZMod n`. -/
theorem dihedralTwo_cases_iff (n : ℕ) (a b z : ZMod n × ZMod n) :
    (rot (ofAdd a) / rot (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * rot (ofAdd b) = rot (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / rot (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (rot (ofAdd a) / refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * rot (ofAdd b) = refl (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) :=
  genDih_cases_iff a b z

/-- Appendix B, Cases 1.1.1-2.2.2 in `GeneralizedDihedral (Multiplicative (ZMod (n ^ 2)))`:
equivalence of each rotation/reflection product or quotient with the target equation in
`ZMod (n ^ 2)`. -/
theorem dihedralSquare_cases_iff (n : ℕ) (a b z : ZMod (n ^ 2)) :
    (rot (ofAdd a) / rot (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * rot (ofAdd b) = rot (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * refl (ofAdd b) = rot (ofAdd z) ↔ a - b = z) ∧
      (refl (ofAdd a) / rot (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (rot (ofAdd a) / refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) ∧
      (refl (ofAdd a) * rot (ofAdd b) = refl (ofAdd z) ↔ a - b = z) ∧
      (rot (ofAdd a) * refl (ofAdd b) = refl (ofAdd z) ↔ a + b = z) :=
  genDih_cases_iff a b z

end DihedralReduction

/-! ### 5. Lemma `eqnumcollisions` -/

section EqNumCollisions

private theorem card_zmod_even_val (m : ℕ) [NeZero m] (hm : Even m) :
    #(Finset.univ.filter fun x : ZMod m ↦ Even x.val) = m / 2 := by
  classical
  rcases hm with ⟨k, hk⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hopp : ∀ x : ZMod m, Even (x + 1).val ↔ ¬ Even x.val := by
    intro x
    have hx_lt : x.val < m := ZMod.val_lt x
    have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega : m ≠ 1)
    rw [ZMod.val_add, h1]
    by_cases htop : x.val + 1 = m
    · rw [htop, Nat.mod_self]
      have hodd : ¬ Even x.val := by rintro ⟨t, ht⟩; omega
      simp [hodd]
    · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < m)]
      constructor
      · rintro ⟨t, ht⟩ ⟨s, hs⟩; omega
      · intro hnot
        rcases Nat.not_even_iff_odd.mp hnot with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩
  have hbij :
      #(Finset.univ.filter fun x : ZMod m ↦ Even x.val) =
        #(Finset.univ.filter fun x : ZMod m ↦ ¬ Even x.val) := by
    refine Finset.card_bij (fun x _ ↦ x - 1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hev
      exact (hopp (x - 1)).mp (by rw [sub_add_cancel]; exact hx.2) hev
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨y + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hopp y).mpr hy.2⟩,
        add_sub_cancel_right y 1⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod m)))
    (fun x ↦ Even x.val)
  rw [Finset.card_univ, ZMod.card, ← hbij] at hsplit
  omega

/-- Explicit formula for `totalCollisionCountTwo n` when `n` is odd. -/
theorem totalCollisionCountTwo_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    totalCollisionCountTwo n =
      n ^ 2 * (((n ^ 2 + 1) / 2) ^ 2 + ((n ^ 2 + 1) / 2) * n ^ 2 + n ^ 4) := by
  rw [totalCollisionCountTwo_def]
  simp only [unorderedPairSumCountTwo_of_odd n hn, pairDiffCountTwo_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq, smul_eq_mul]
  ring

/-- Explicit formula for `totalCollisionCountSquare n` when `n` is odd. -/
theorem totalCollisionCountSquare_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    totalCollisionCountSquare n =
      n ^ 2 * (((n ^ 2 + 1) / 2) ^ 2 + ((n ^ 2 + 1) / 2) * n ^ 2 + n ^ 4) := by
  rw [totalCollisionCountSquare_def]
  simp only [unorderedPairSumCountSquare_of_odd n hn, pairDiffCountSquare_eq, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

/-- Explicit polynomial formula for `totalCollisionCountTwo (2 * k)`. -/
theorem totalCollisionCountTwo_even {n k : ℕ} [NeZero n] (hn : n = 2 * k) :
    totalCollisionCountTwo n = 112 * k ^ 6 + 16 * k ^ 4 + 4 * k ^ 2 := by
  classical
  have heven : Even n := ⟨k, by omega⟩
  have hdiv4 : n ^ 2 / 2 = 2 * k ^ 2 := by rw [hn]; ring_nf; omega
  have hdiv4p4 : (n ^ 2 + 4) / 2 = 2 * k ^ 2 + 2 := by rw [hn]; ring_nf; omega
  let P : ZMod n × ZMod n → Prop := fun z ↦ Even z.1.val ∧ Even z.2.val
  let f : ZMod n × ZMod n → ℕ := fun z ↦
    unorderedPairSumCountTwo n z ^ 2 +
      unorderedPairSumCountTwo n z * pairDiffCountTwo n z + pairDiffCountTwo n z ^ 2
  have hsplit :
      totalCollisionCountTwo n =
        (∑ z ∈ Finset.univ.filter P, f z) + (∑ z ∈ Finset.univ.filter (fun z ↦ ¬ P z), f z) := by
    rw [totalCollisionCountTwo_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hcard_even : #(Finset.univ.filter P) = k ^ 2 := by
    have hprod :
        (Finset.univ.filter P) =
          (Finset.univ.filter fun a : ZMod n ↦ Even a.val) ×ˢ
            (Finset.univ.filter fun b : ZMod n ↦ Even b.val) := by ext z; simp [P]
    rw [hprod, Finset.card_product, card_zmod_even_val n heven, hn, Nat.mul_div_right _ (by decide),
      sq]
  have hcard_odd : #(Finset.univ.filter (fun z ↦ ¬ P z)) = 3 * k ^ 2 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod n × ZMod n))) P
    have hnn : n * n = 4 * k ^ 2 := by rw [hn]; ring
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, hcard_even, hnn] at hsum
    omega
  have hsum_even :
      ∀ z ∈ Finset.univ.filter P,
        f z = (2 * k ^ 2 + 2) ^ 2 + (2 * k ^ 2 + 2) * (4 * k ^ 2) + (4 * k ^ 2) ^ 2 := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    dsimp [f]
    rw [unorderedPairSumCountTwo_of_even_even n heven hz'.1 hz'.2, pairDiffCountTwo_eq, hdiv4p4, hn]
    ring
  have hsum_odd :
      ∀ z ∈ Finset.univ.filter (fun z ↦ ¬ P z),
        f z = (2 * k ^ 2) ^ 2 + (2 * k ^ 2) * (4 * k ^ 2) + (4 * k ^ 2) ^ 2 := by
    intro z hz
    have hz' : ¬ (Even z.1.val ∧ Even z.2.val) := (Finset.mem_filter.mp hz).2
    have hodd : Odd z.1.val ∨ Odd z.2.val := by
      rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
      tauto
    dsimp [f]
    rw [unorderedPairSumCountTwo_of_even_odd n heven hodd, pairDiffCountTwo_eq, hdiv4, hn]
    ring
  rw [hsplit, Finset.sum_congr rfl hsum_even, Finset.sum_congr rfl hsum_odd,
    Finset.sum_const, Finset.sum_const, hcard_even, hcard_odd, smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit polynomial formula for `totalCollisionCountSquare (2 * k)`. -/
theorem totalCollisionCountSquare_even {n k : ℕ} [NeZero n] (hn : n = 2 * k) :
    totalCollisionCountSquare n = 112 * k ^ 6 + 16 * k ^ 4 + 2 * k ^ 2 := by
  classical
  have heven : Even n := ⟨k, by omega⟩
  have hsq_even : Even (n ^ 2) := Nat.even_pow.mpr ⟨heven, by decide⟩
  have hdiv2 : n ^ 2 / 2 = 2 * k ^ 2 := by rw [hn]; ring_nf; omega
  have hdiv2p2 : (n ^ 2 + 2) / 2 = 2 * k ^ 2 + 1 := by rw [hn]; ring_nf; omega
  let g : ZMod (n ^ 2) → ℕ := fun z ↦
    unorderedPairSumCountSquare n z ^ 2 +
      unorderedPairSumCountSquare n z * pairDiffCountSquare n z + pairDiffCountSquare n z ^ 2
  have hsplit :
      totalCollisionCountSquare n =
        (∑ z ∈ Finset.univ.filter (fun z : ZMod (n ^ 2) ↦ Even z.val), g z) +
          (∑ z ∈ Finset.univ.filter (fun z : ZMod (n ^ 2) ↦ ¬ Even z.val), g z) := by
    rw [totalCollisionCountSquare_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ZMod (n ^ 2) ↦ Even z.val)]
  have hcard_even :
      #(Finset.univ.filter fun z : ZMod (n ^ 2) ↦ Even z.val) = 2 * k ^ 2 := by
    rw [card_zmod_even_val (n ^ 2) hsq_even, hdiv2]
  have hcard_odd :
      #(Finset.univ.filter fun z : ZMod (n ^ 2) ↦ ¬ Even z.val) = 2 * k ^ 2 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (n ^ 2)))) (fun z ↦ Even z.val)
    have hcard : Fintype.card (ZMod (n ^ 2)) = 4 * k ^ 2 := by rw [ZMod.card, hn]; ring
    rw [Finset.card_univ, hcard, hcard_even] at hsum
    omega
  have hsum_even :
      ∀ z ∈ Finset.univ.filter (fun z : ZMod (n ^ 2) ↦ Even z.val),
        g z = (2 * k ^ 2 + 1) ^ 2 + (2 * k ^ 2 + 1) * (4 * k ^ 2) + (4 * k ^ 2) ^ 2 := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    dsimp [g]
    rw [unorderedPairSumCountSquare_of_even_even n heven hz', pairDiffCountSquare_eq, hdiv2p2, hn]
    ring
  have hsum_odd :
      ∀ z ∈ Finset.univ.filter (fun z : ZMod (n ^ 2) ↦ ¬ Even z.val),
        g z = (2 * k ^ 2) ^ 2 + (2 * k ^ 2) * (4 * k ^ 2) + (4 * k ^ 2) ^ 2 := by
    intro z hz
    have hz' : Odd z.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hz).2
    dsimp [g]
    rw [unorderedPairSumCountSquare_of_even_odd n heven hz', pairDiffCountSquare_eq, hdiv2, hn]
    ring
  rw [hsplit, Finset.sum_congr rfl hsum_even, Finset.sum_congr rfl hsum_odd,
    Finset.sum_const, Finset.sum_const, hcard_even, hcard_odd, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact excess of `totalCollisionCountTwo n` over `totalCollisionCountSquare n` when `n` is
even. -/
theorem totalCollisionCountTwo_sub_totalCollisionCountSquare_of_even (n : ℕ) [NeZero n]
    (hn : Even n) :
    totalCollisionCountTwo n - totalCollisionCountSquare n = n ^ 2 / 2 := by
  rcases hn with ⟨k, hk⟩
  have hk2 : n = 2 * k := by omega
  rw [totalCollisionCountTwo_even hk2, totalCollisionCountSquare_even hk2, hk2]
  have hdiv : (2 * k) ^ 2 / 2 = 2 * k ^ 2 := by ring_nf; omega
  rw [hdiv]
  omega

/-- When `n` is even (`n ≠ 0`), `ZMod n × ZMod n` has strictly more collisions than
`ZMod (n ^ 2)`. -/
theorem totalCollisionCountSquare_lt_totalCollisionCountTwo_of_even (n : ℕ) [NeZero n]
    (hn : Even n) :
    totalCollisionCountSquare n < totalCollisionCountTwo n := by
  rcases hn with ⟨k, hk⟩
  have hne : n ≠ 0 := NeZero.ne n
  have hk_pos : 0 < k := by omega
  have hk2 : n = 2 * k := by omega
  rw [totalCollisionCountTwo_even hk2, totalCollisionCountSquare_even hk2]
  have hk_sq : 0 < k ^ 2 := sq_pos_of_pos hk_pos
  omega

/-- Lemma `eqnumcollisions`: the total collision counts of $\mathrm{Dih}(\mathbb{Z}_n^2)$ and
$\mathrm{Dih}(\mathbb{Z}_{n^2})$ are equal if and only if `n` is odd. -/
theorem totalCollisionCountTwo_eq_totalCollisionCountSquare_iff (n : ℕ) [NeZero n] :
    totalCollisionCountTwo n = totalCollisionCountSquare n ↔ Odd n := by
  constructor
  · intro heq
    by_contra hnot
    have heven : Even n := Nat.not_odd_iff_even.mp hnot
    have hlt := totalCollisionCountSquare_lt_totalCollisionCountTwo_of_even n heven
    omega
  · intro hodd
    rw [totalCollisionCountTwo_odd n hodd, totalCollisionCountSquare_odd n hodd]

end EqNumCollisions

end Papers.arxiv_2210_00669

end
