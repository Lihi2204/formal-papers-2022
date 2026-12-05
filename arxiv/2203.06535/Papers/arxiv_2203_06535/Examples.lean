module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2203_06535.Automaton
public import Papers.arxiv_2203_06535.Bucher
public import Papers.arxiv_2203_06535.Conditions
public import Papers.arxiv_2203_06535.Defs
public import Papers.arxiv_2203_06535.SpecialClasses

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Examples, Automaton Computation, and Witnesses

This module formalizes the concrete examples from Section 3 and the Appendix of Ondřej Klíma and
Jonatan Kolegar, *Well Quasi-Orders Arising from Finite Ordered Semigroups* (`arXiv:2203.06535`),
along with the Case-1 counterexample for literal Proposition `p:bucher` (3) (`main.tex:314`):

* **Example `ex:potvurka`** (`main.tex:377-400`): the 15-element free left-regular band
  `FLRB3` ($\mathcal{F}_{LRB}(3)$) with the Fig. 1 order satisfies condition `(1)` but is not
  congenial (its two-sided language `twoSidedLang` is avoided by `(abc)^∞`).
* **Example `ex:brandt`** (`main.tex:406-429`): the 5-element Brandt semigroup `BrandtB2` with
  its two ordered variants `BrandtB2Plus` ($B_2^+$, not congenial via the infinite antichain
  `a^i`) and `BrandtB2Minus` ($B_2^-$, congenial via `0-CS^-`, via the unavoidable set
  `{a^2, aba, b^2}`, and via the anti-natural order on `BrandtB2`).
* **Case-1 counterexample to literal `p:bucher` (3)** (`main.tex:314`):
  `bucher_literal_oneside_counterexample`, showing `oneSidedLangWithEmpty brandtPlusHom` is
  unavoidable while `leSigma brandtPlusHom` is not a WQO.
* **Appendix Automaton Example (`fig:my_label2`, `main.tex:993-1033`)**: for `brandtPlusHom`,
  the automaton has exactly `1025` states (`card_automatonState_brandtPlusHom`) and at most `17`
  reachable states (`card_reachable_brandtPlusHom_le`).
* **Equality-ordered chain witness**: `TwoChain` witnesses `IsChainOfSimple`, `SatisfiesPolstar`,
  and `IsCongenial`.
-/

public section

namespace Papers.arxiv_2203_06535

/-! ### Example `ex:potvurka` (`main.tex:377-400`): Free Left-Regular Band `FLRB3` -/

section FLRB3

/-- The 15 elements of the free left-regular band `F_LRB(3)` on three generators `a, b, c`
(`main.tex:377-392`). -/
inductive FLRB3 : Type
  | a | b | c
  | ab | ac | ba | bc | ca | cb
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq, Repr

/-- Explicit equivalence between `FLRB3` and `Fin 15`. -/
def flrb3EquivFin : FLRB3 ≃ Fin 15 where
  toFun
    | .a => 0 | .b => 1 | .c => 2
    | .ab => 3 | .ac => 4 | .ba => 5 | .bc => 6 | .ca => 7 | .cb => 8
    | .abc => 9 | .acb => 10 | .bac => 11 | .bca => 12 | .cab => 13 | .cba => 14
  invFun
    | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .ab | ⟨4, _⟩ => .ac | ⟨5, _⟩ => .ba
    | ⟨6, _⟩ => .bc | ⟨7, _⟩ => .ca | ⟨8, _⟩ => .cb
    | ⟨9, _⟩ => .abc | ⟨10, _⟩ => .acb | ⟨11, _⟩ => .bac
    | ⟨12, _⟩ => .bca | ⟨13, _⟩ => .cab | ⟨14, _⟩ => .cba
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypeFLRB3 : Fintype FLRB3 :=
  Fintype.ofEquiv (Fin 15) flrb3EquivFin.symm

/-- `F_LRB(3)` has cardinality `15` (`main.tex:379`). -/
theorem card_flrb3 : Fintype.card FLRB3 = 15 := by
  rw [Fintype.card_congr flrb3EquivFin]
  exact Fintype.card_fin 15

/-- Canonical deduplicated word over `Fin 3` representing an element of `FLRB3`. -/
def FLRB3.toWord : FLRB3 → List (Fin 3)
  | .a => [0] | .b => [1] | .c => [2]
  | .ab => [0, 1] | .ac => [0, 2] | .ba => [1, 0]
  | .bc => [1, 2] | .ca => [2, 0] | .cb => [2, 1]
  | .abc => [0, 1, 2] | .acb => [0, 2, 1] | .bac => [1, 0, 2]
  | .bca => [1, 2, 0] | .cab => [2, 0, 1] | .cba => [2, 1, 0]

private def flrb3OfWord : List (Fin 3) → FLRB3
  | [0] => .a | [1] => .b | [2] => .c
  | [0, 1] => .ab | [0, 2] => .ac | [1, 0] => .ba
  | [1, 2] => .bc | [2, 0] => .ca | [2, 1] => .cb
  | [0, 1, 2] => .abc | [0, 2, 1] => .acb | [1, 0, 2] => .bac
  | [1, 2, 0] => .bca | [2, 0, 1] => .cab | [2, 1, 0] => .cba
  | _ => .a

private def dedupAppend (l₁ l₂ : List (Fin 3)) : List (Fin 3) :=
  l₁ ++ l₂.filter (fun x ↦ !l₁.contains x)

private theorem dedupAppend_assoc (l₁ l₂ l₃ : List (Fin 3)) :
    dedupAppend (dedupAppend l₁ l₂) l₃ = dedupAppend l₁ (dedupAppend l₂ l₃) := by
  simp only [dedupAppend, List.filter_append, List.filter_filter, List.append_assoc]
  congr 2
  apply List.filter_congr
  intro x _
  by_cases h1 : x ∈ l₁ <;> by_cases h2 : x ∈ l₂ <;> simp [h1, h2]

private theorem flrb3OfWord_toWord (x : FLRB3) : flrb3OfWord x.toWord = x := by
  cases x <;> rfl

private theorem toWord_flrb3OfWord_dedupAppend (x y : FLRB3) :
    (flrb3OfWord (dedupAppend x.toWord y.toWord)).toWord = dedupAppend x.toWord y.toWord := by
  cases x <;> cases y <;> rfl

/-- Left-regular band multiplication on `FLRB3`: concatenate words and keep only the first
occurrence of each letter (`main.tex:393-395`). -/
def FLRB3.mul (x y : FLRB3) : FLRB3 :=
  flrb3OfWord (dedupAppend x.toWord y.toWord)

private theorem toWord_flrb3Mul (x y : FLRB3) :
    (FLRB3.mul x y).toWord = dedupAppend x.toWord y.toWord :=
  toWord_flrb3OfWord_dedupAppend x y

instance instSemigroupFLRB3 : Semigroup FLRB3 where
  mul := FLRB3.mul
  mul_assoc x y z := by
    change FLRB3.mul (FLRB3.mul x y) z = FLRB3.mul x (FLRB3.mul y z)
    have h1 : (FLRB3.mul (FLRB3.mul x y) z).toWord =
        dedupAppend (dedupAppend x.toWord y.toWord) z.toWord := by
      rw [toWord_flrb3Mul, toWord_flrb3Mul]
    have h2 : (FLRB3.mul x (FLRB3.mul y z)).toWord =
        dedupAppend x.toWord (dedupAppend y.toWord z.toWord) := by
      rw [toWord_flrb3Mul, toWord_flrb3Mul]
    have h3 : (FLRB3.mul (FLRB3.mul x y) z).toWord = (FLRB3.mul x (FLRB3.mul y z)).toWord := by
      rw [h1, h2, dedupAppend_assoc]
    rw [← flrb3OfWord_toWord (FLRB3.mul (FLRB3.mul x y) z),
      ← flrb3OfWord_toWord (FLRB3.mul x (FLRB3.mul y z)), h3]

/-- `FLRB3` satisfies the idempotent identity `x * x = x` (`main.tex:378`). -/
theorem flrb3_mul_self (x : FLRB3) : x * x = x := by
  cases x <;> rfl

/-- `FLRB3` satisfies the left-regular band identity `x * y * x = x * y` (`main.tex:378`). -/
theorem flrb3_mul_mul_self (x y : FLRB3) : x * y * x = x * y := by
  cases x <;> cases y <;> rfl

/-- Decidable partial order on `FLRB3` depicted in Fig. 1 (`main.tex:381-392`):
three disjoint components `a < ac < acb > abc > ab`, `b < ba < bac > bca > bc`, and
`c < cb < cba > cab > ca`. -/
def FLRB3.leBool : FLRB3 → FLRB3 → Bool
  | x, y =>
    if x == y then true
    else match x, y with
      | .a, .ac | .a, .acb | .ac, .acb | .ab, .abc | .ab, .acb | .abc, .acb => true
      | .b, .ba | .b, .bac | .ba, .bac | .bc, .bca | .bc, .bac | .bca, .bac => true
      | .c, .cb | .c, .cba | .cb, .cba | .ca, .cab | .ca, .cba | .cab, .cba => true
      | _, _ => false

instance instPartialOrderFLRB3 : PartialOrder FLRB3 where
  le x y := FLRB3.leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> first
      | exact absurd h1 (by decide)
      | (cases z <;> first | exact absurd h2 (by decide) | rfl)
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

instance instDecidableLEFLRB3 : DecidableRel (· ≤ · : FLRB3 → FLRB3 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (FLRB3.leBool x y = true))

instance instMulLeftMonoFLRB3 : MulLeftMono FLRB3 where
  elim u x y h := by
    cases x <;> cases y <;> first
      | exact absurd h (by decide)
      | (cases u <;> rfl)

instance instMulRightMonoFLRB3 : MulRightMono FLRB3 where
  elim u x y h := by
    cases x <;> cases y <;> first
      | exact absurd h (by decide)
      | (cases u <;> rfl)

/-- In `FLRB3`, every element is idempotent, so `omegaPow x = x`. -/
theorem omegaPow_flrb3 (x : FLRB3) : omegaPow x = x :=
  omegaPow_eq_self_of_isIdempotentElem (flrb3_mul_self x)

/-- **Example `ex:potvurka` part 1** (`main.tex:396`): `FLRB3` satisfies condition `(1)`. -/
theorem flrb3_satisfiesCond1 : SatisfiesCond1 FLRB3 := by
  rw [satisfiesCond1_iff]
  intro s t
  rw [omegaPow_flrb3]
  cases s <;> cases t <;> decide

/-- Canonical surjective homomorphism `σ : {a, b, c}^+ → FLRB3` (`main.tex:398`). -/
def flrb3Hom : FreeSemigroup (Fin 3) →ₙ* FLRB3 :=
  FreeSemigroup.lift fun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c

/-- `flrb3Hom` is surjective onto `FLRB3`. -/
theorem flrb3Hom_surjective : Function.Surjective flrb3Hom := by
  intro x
  cases x with
  | a => exact ⟨FreeSemigroup.of 0, rfl⟩
  | b => exact ⟨FreeSemigroup.of 1, rfl⟩
  | c => exact ⟨FreeSemigroup.of 2, rfl⟩
  | ab => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1, rfl⟩
  | ac => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 2, rfl⟩
  | ba => exact ⟨FreeSemigroup.of 1 * FreeSemigroup.of 0, rfl⟩
  | bc => exact ⟨FreeSemigroup.of 1 * FreeSemigroup.of 2, rfl⟩
  | ca => exact ⟨FreeSemigroup.of 2 * FreeSemigroup.of 0, rfl⟩
  | cb => exact ⟨FreeSemigroup.of 2 * FreeSemigroup.of 1, rfl⟩
  | abc => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2, rfl⟩
  | acb => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 2 * FreeSemigroup.of 1, rfl⟩
  | bac => exact ⟨FreeSemigroup.of 1 * FreeSemigroup.of 0 * FreeSemigroup.of 2, rfl⟩
  | bca => exact ⟨FreeSemigroup.of 1 * FreeSemigroup.of 2 * FreeSemigroup.of 0, rfl⟩
  | cab => exact ⟨FreeSemigroup.of 2 * FreeSemigroup.of 0 * FreeSemigroup.of 1, rfl⟩
  | cba => exact ⟨FreeSemigroup.of 2 * FreeSemigroup.of 1 * FreeSemigroup.of 0, rfl⟩

/-- **Example `ex:potvurka` part 2** (`main.tex:399-400`): `FLRB3` is NOT congenial, showing
condition `(1)` does not characterize congeniality. -/
theorem flrb3_not_isCongenial : ¬IsCongenial FLRB3 := by
  intro hcong
  let triple : Fin 3 → FLRB3 := fun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
  obtain ⟨i, hi⟩ := (isCongenial_iff_forall_cyclic_omegaPow (S := FLRB3)).mp hcong 2 triple
  rw [omegaPow_flrb3] at hi
  fin_cases i
  · have hcyc : cyclicProd triple 0 = .bca := by
      rw [cyclicProd_eq_subprod, subprod_succ _ 0 1 (by decide) (by decide),
        subprod_succ _ 0 0 le_rfl (by decide), subprod_self]
      rfl
    change FLRB3.a ≤ FLRB3.a * cyclicProd triple 0 at hi
    rw [hcyc] at hi
    exact absurd hi (by decide)
  · have hcyc : cyclicProd triple 1 = .cab := by
      rw [cyclicProd_eq_subprod, subprod_succ _ 0 1 (by decide) (by decide),
        subprod_succ _ 0 0 le_rfl (by decide), subprod_self]
      rfl
    change FLRB3.b ≤ FLRB3.b * cyclicProd triple 1 at hi
    rw [hcyc] at hi
    exact absurd hi (by decide)
  · have hcyc : cyclicProd triple 2 = .abc := by
      rw [cyclicProd_eq_subprod, subprod_succ _ 0 1 (by decide) (by decide),
        subprod_succ _ 0 0 le_rfl (by decide), subprod_self]
      rfl
    change FLRB3.c ≤ FLRB3.c * cyclicProd triple 2 at hi
    rw [hcyc] at hi
    exact absurd hi (by decide)

/-- Explicit avoidance witness from Example `ex:potvurka` (`main.tex:398-400`): the periodic
infinite word `(abc)^∞` avoids `twoSidedLang flrb3Hom`. -/
theorem flrb3_periodic_abc_avoids_twoSidedLang :
    let u : FreeSemigroup (Fin 3) :=
      FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2
    ∀ w ∈ twoSidedLang flrb3Hom, ¬IsFactorOfOmega w (periodicOmega u) := by
  intro u w hw hfac
  rw [mem_twoSidedLang_iff] at hw
  obtain ⟨z, hz_len, rfl, hfl, hle⟩ := hw
  rw [isFactorOfOmega_iff] at hfac
  obtain ⟨pos, hpos⟩ := hfac
  have hu_len : u.length = 3 := rfl
  have hu_per : ∀ k : ℕ, periodicOmega u k = ⟨k % 3, Nat.mod_lt k (by decide)⟩ := by
    intro k
    have hq : (toList u)[k % u.length]? = some (periodicOmega u k) := by
      rw [periodicOmega_apply,
        List.getElem?_eq_getElem (by rw [length_toList]; exact Nat.mod_lt k (Nat.succ_pos _))]
      rfl
    have htl : toList u = [0, 1, 2] := rfl
    rw [hu_len, htl] at hq
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · rw [h0] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      exact Fin.ext (by rw [← hq]; exact h0.symm)
    · rw [h1] at hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq
      exact Fin.ext (by rw [← hq]; exact h1.symm)
    · rw [h2] at hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq
      exact Fin.ext (by rw [← hq]; exact h2.symm)
  have hz_get : ∀ t (ht : t < z.length),
      (toList z)[t]'(by rw [length_toList]; exact ht) =
        ⟨(pos + t) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro t ht
    have hq : (toList z)[t]? = some (periodicOmega u (pos + t)) := by
      rw [← hpos]
      simp only [Cslib.ωSequence.extract_eq_drop_take, Nat.add_sub_cancel_left]
      have ht' : t < (toList z).length := by rw [length_toList]; exact ht
      rw [Cslib.ωSequence.getElem?_take (k := t) ht']
      change some (periodicOmega u (t + pos)) = _
      rw [Nat.add_comm]
    rw [List.getElem?_eq_getElem (by rw [length_toList]; exact ht), Option.some.injEq, hu_per] at hq
    exact hq
  have hfirst_val : (firstLetter z).val = pos % 3 := by
    have h0 := hz_get 0 (by omega)
    have hfl0 : firstLetter z = (toList z)[0]'(by rw [length_toList]; omega) := rfl
    rw [hfl0, h0]
    simp
  have hlast_val : (lastLetter z).val = (pos + (z.length - 1)) % 3 := by
    have hlast := hz_get (z.length - 1) (by omega)
    have hll0 : lastLetter z = (toList z)[z.length - 1]'(by rw [length_toList]; omega) := by
      simp [lastLetter_eq_getLast, List.getLast_eq_getElem, length_toList]
    rw [hll0, hlast]
  have hge4 : 4 ≤ z.length := by
    have hmod_eq : pos % 3 = (pos + (z.length - 1)) % 3 := by
      rw [← hfirst_val, ← hlast_val, hfl]
    omega
  have hz_pref : ∃ z₁ z₂ : FreeSemigroup (Fin 3), z = z₁ * z₂ ∧
      toList z₁ = [⟨pos % 3, Nat.mod_lt _ (by decide)⟩,
        ⟨(pos + 1) % 3, Nat.mod_lt _ (by decide)⟩,
        ⟨(pos + 2) % 3, Nat.mod_lt _ (by decide)⟩] := by
    let p₁ : List (Fin 3) := (toList z).take 3
    let p₂ : List (Fin 3) := (toList z).drop 3
    have hp1_ne : p₁ ≠ [] := by
      intro h; have := congrArg List.length h; simp [p₁, length_toList] at this; omega
    have hp2_ne : p₂ ≠ [] := by
      intro h; have := congrArg List.length h; simp [p₂, length_toList] at this; omega
    refine ⟨ofList p₁ hp1_ne, ofList p₂ hp2_ne, ?_, ?_⟩
    · apply toList_injective
      rw [toList_mul, toList_ofList, toList_ofList, List.take_append_drop]
    · rw [toList_ofList]
      apply List.ext_getElem
      · simp [p₁, length_toList]; omega
      · intro k hk₁ hk₂
        have hk3 : k < 3 := by simp [p₁, length_toList] at hk₁; omega
        simp only [p₁, List.getElem_take]
        rw [hz_get k (by omega)]
        interval_cases k <;> simp
  obtain ⟨z₁, z₂, rfl, hz1_list⟩ := hz_pref
  have hz1_eq : z₁ = FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩ *
      FreeSemigroup.of ⟨(pos + 1) % 3, Nat.mod_lt _ (by decide)⟩ *
      FreeSemigroup.of ⟨(pos + 2) % 3, Nat.mod_lt _ (by decide)⟩ := by
    apply toList_injective
    simpa [toList_mul, toList_of] using hz1_list
  have hfirst_eq : firstLetter (z₁ * z₂) = ⟨pos % 3, Nat.mod_lt _ (by decide)⟩ := by
    rw [firstLetter_mul, hz1_eq]
    rfl
  rw [hfirst_eq, map_mul, hz1_eq] at hle
  have habsorb : ∀ x : FLRB3,
      (FLRB3.abc * x = .abc) ∧ (FLRB3.bca * x = .bca) ∧ (FLRB3.cab * x = .cab) := by
    intro x; cases x <;> decide
  have hmod3 : pos % 3 = 0 ∨ pos % 3 = 1 ∨ pos % 3 = 2 := by omega
  rcases hmod3 with h0 | h1 | h2
  · have h1' : (pos + 1) % 3 = 1 := by omega
    have h2' : (pos + 2) % 3 = 2 := by omega
    have hev : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 1) % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 2) % 3, Nat.mod_lt _ (by decide)⟩) = .abc := by
      simp only [h0, h1', h2']; rfl
    have ha : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩) = .a := by
      simp only [h0]; rfl
    rw [hev, ha, (habsorb _).1] at hle
    exact absurd hle (by decide)
  · have h1' : (pos + 1) % 3 = 2 := by omega
    have h2' : (pos + 2) % 3 = 0 := by omega
    have hev : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 1) % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 2) % 3, Nat.mod_lt _ (by decide)⟩) = .bca := by
      simp only [h1, h1', h2']; rfl
    have hb : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩) = .b := by
      simp only [h1]; rfl
    rw [hev, hb, (habsorb _).2.1] at hle
    exact absurd hle (by decide)
  · have h1' : (pos + 1) % 3 = 0 := by omega
    have h2' : (pos + 2) % 3 = 1 := by omega
    have hev : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 1) % 3, Nat.mod_lt _ (by decide)⟩ *
        FreeSemigroup.of ⟨(pos + 2) % 3, Nat.mod_lt _ (by decide)⟩) = .cab := by
      simp only [h2, h1', h2']; rfl
    have hc : flrb3Hom (FreeSemigroup.of ⟨pos % 3, Nat.mod_lt _ (by decide)⟩) = .c := by
      simp only [h2]; rfl
    rw [hev, hc, (habsorb _).2.2] at hle
    exact absurd hle (by decide)

end FLRB3

/-! ### Example `ex:brandt` (`main.tex:406-429`): The 5-Element Brandt Semigroup `B_2` -/

section BrandtB2

/-- The 5-element Brandt semigroup `B_2 = {a, b, ab, ba, 0}` (`main.tex:407-409`). -/
inductive BrandtB2 : Type
  | a | b | ab | ba | zero
  deriving DecidableEq, Repr

/-- Explicit equivalence between `BrandtB2` and `Fin 5`. -/
def brandtEquivFin : BrandtB2 ≃ Fin 5 where
  toFun
    | .a => 0 | .b => 1 | .ab => 2 | .ba => 3 | .zero => 4
  invFun
    | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .ab | ⟨3, _⟩ => .ba | ⟨4, _⟩ => .zero
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypeBrandtB2 : Fintype BrandtB2 :=
  Fintype.ofEquiv (Fin 5) brandtEquivFin.symm

/-- `B_2` has cardinality `5`. -/
theorem card_brandtB2 : Fintype.card BrandtB2 = 5 := by
  rw [Fintype.card_congr brandtEquivFin]
  exact Fintype.card_fin 5

/-- Multiplication table of the 5-element Brandt semigroup `B_2`
(`a² = b² = 0, aba = a, bab = b`). -/
def BrandtB2.mul : BrandtB2 → BrandtB2 → BrandtB2
  | .a, .b => .ab
  | .a, .ba => .a
  | .b, .a => .ba
  | .b, .ab => .b
  | .ab, .a => .a
  | .ab, .ab => .ab
  | .ba, .b => .b
  | .ba, .ba => .ba
  | _, _ => .zero

instance instSemigroupWithZeroBrandtB2 : SemigroupWithZero BrandtB2 where
  mul := BrandtB2.mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  zero := .zero
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

/-- Semigroup inversion on `B_2` (`a⁻¹ = b, b⁻¹ = a`, idempotents fixed). -/
def BrandtB2.inv : BrandtB2 → BrandtB2
  | .a => .b | .b => .a | .ab => .ab | .ba => .ba | .zero => .zero

instance instInverseSemigroupBrandtB2 : InverseSemigroup BrandtB2 where
  inv := BrandtB2.inv
  mul_inv_mul x := by cases x <;> rfl
  inv_mul_inv x := by cases x <;> rfl
  inv_unique {x y} h1 h2 := by
    cases x <;> cases y <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- `B_2` is `0`-simple (`main.tex:407-409`, `main.tex:876-881`). -/
theorem isZeroSimple_brandtB2 : IsZeroSimple BrandtB2 := by
  rw [isZeroSimple_iff]
  refine ⟨⟨.a, .zero, by decide⟩, fun I hI ↦ ?_⟩
  rw [isSemigroupIdeal_iff] at hI
  obtain ⟨⟨u, hu⟩, hR, hL⟩ := hI
  by_cases hnz : ∃ x ∈ I, x ≠ (0 : BrandtB2)
  · right
    obtain ⟨x, hxI, hxne⟩ := hnz
    have haI : BrandtB2.a ∈ I := by
      cases x with
      | a => exact hxI
      | b => exact hL _ (hR _ hxI .a) .a
      | ab => exact hR _ hxI .a
      | ba => exact hL _ hxI .a
      | zero => exact absurd rfl hxne
    ext y
    simp only [Set.mem_univ, iff_true]
    cases y with
    | a => exact haI
    | b => exact hL _ (hR _ haI .b) .b
    | ab => exact hR _ haI .b
    | ba => exact hL _ haI .b
    | zero => exact hR _ haI .a
  · left
    push Not at hnz
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · exact hnz y
    · intro hy; rw [hy, ← hnz u hu]; exact hu

/-- `B_2^+`: `BrandtB2` ordered with `0` as the bottom element (`main.tex:410-421`). -/
@[expose] def BrandtB2Plus := BrandtB2

/-- `B_2^-`: `BrandtB2` ordered with `0` as the top element (`main.tex:410-421`). -/
@[expose] def BrandtB2Minus := BrandtB2

/-- Inclusion `BrandtB2 → BrandtB2Plus`. -/
@[expose] def toBrandtPlus (x : BrandtB2) : BrandtB2Plus := x

/-- Inclusion `BrandtB2 → BrandtB2Minus`. -/
@[expose] def toBrandtMinus (x : BrandtB2) : BrandtB2Minus := x

instance instFintypeBrandtB2Plus : Fintype BrandtB2Plus := instFintypeBrandtB2
instance instDecidableEqBrandtB2Plus : DecidableEq BrandtB2Plus :=
  inferInstanceAs (DecidableEq BrandtB2)
instance instSemigroupWithZeroBrandtB2Plus : SemigroupWithZero BrandtB2Plus :=
  instSemigroupWithZeroBrandtB2

instance instPartialOrderBrandtB2Plus : PartialOrder BrandtB2Plus where
  le x y := x = y ∨ x = (0 : BrandtB2Plus)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  le_antisymm _ _ h1 h2 := by
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | h
      · rfl
      · exact h.symm

instance instDecidableLEBrandtB2Plus : DecidableRel (· ≤ · : BrandtB2Plus → BrandtB2Plus → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x = (0 : BrandtB2Plus)))

instance instMulLeftMonoBrandtB2Plus : MulLeftMono BrandtB2Plus where
  elim := by
    rintro u x y (rfl | rfl)
    · exact le_rfl
    · right; exact mul_zero u

instance instMulRightMonoBrandtB2Plus : MulRightMono BrandtB2Plus where
  elim := by
    rintro u x y (rfl | rfl)
    · exact le_rfl
    · right; exact zero_mul u

instance instFintypeBrandtB2Minus : Fintype BrandtB2Minus := instFintypeBrandtB2
instance instDecidableEqBrandtB2Minus : DecidableEq BrandtB2Minus :=
  inferInstanceAs (DecidableEq BrandtB2)
instance instSemigroupWithZeroBrandtB2Minus : SemigroupWithZero BrandtB2Minus :=
  instSemigroupWithZeroBrandtB2

instance instPartialOrderBrandtB2Minus : PartialOrder BrandtB2Minus where
  le x y := x = y ∨ y = (0 : BrandtB2Minus)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · rcases h2 with rfl | h
      · exact Or.inr rfl
      · exact Or.inr h
  le_antisymm _ _ h1 h2 := by
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | h
      · rfl
      · exact h

instance instDecidableLEBrandtB2Minus :
    DecidableRel (· ≤ · : BrandtB2Minus → BrandtB2Minus → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y = (0 : BrandtB2Minus)))

instance instMulLeftMonoBrandtB2Minus : MulLeftMono BrandtB2Minus where
  elim := by
    rintro u x y (rfl | rfl)
    · exact le_rfl
    · right; exact mul_zero u

instance instMulRightMonoBrandtB2Minus : MulRightMono BrandtB2Minus where
  elim := by
    rintro u x y (rfl | rfl)
    · exact le_rfl
    · right; exact zero_mul u

/-- Canonical surjective homomorphism `σ : {a, b}^+ → B_2^+` (`main.tex:422`). -/
def brandtPlusHom : FreeSemigroup (Fin 2) →ₙ* BrandtB2Plus :=
  FreeSemigroup.lift fun
    | ⟨0, _⟩ => toBrandtPlus .a
    | ⟨1, _⟩ => toBrandtPlus .b

/-- Canonical surjective homomorphism `σ : {a, b}^+ → B_2^-` (`main.tex:422`). -/
def brandtMinusHom : FreeSemigroup (Fin 2) →ₙ* BrandtB2Minus :=
  FreeSemigroup.lift fun
    | ⟨0, _⟩ => toBrandtMinus .a
    | ⟨1, _⟩ => toBrandtMinus .b

/-- `brandtPlusHom` is surjective onto `B_2^+`. -/
theorem brandtPlusHom_surjective : Function.Surjective brandtPlusHom := by
  intro x
  cases x with
  | a => exact ⟨FreeSemigroup.of 0, rfl⟩
  | b => exact ⟨FreeSemigroup.of 1, rfl⟩
  | ab => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1, rfl⟩
  | ba => exact ⟨FreeSemigroup.of 1 * FreeSemigroup.of 0, rfl⟩
  | zero => exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 0, rfl⟩

private theorem brandtPlusHom_all_zero_ge_two (w : FreeSemigroup (Fin 2))
    (h0 : ∀ x ∈ toList w, x = 0) (hlen : 2 ≤ w.length) :
    brandtPlusHom w = (0 : BrandtB2Plus) := by
  have hev : ∀ z : FreeSemigroup (Fin 2), (∀ x ∈ toList z, x = 0) →
      (z.length = 1 ∧ brandtPlusHom z = toBrandtPlus .a) ∨
      (2 ≤ z.length ∧ brandtPlusHom z = (0 : BrandtB2Plus)) := by
    intro z hz
    induction z using FreeSemigroup.recOnMul with
    | ih1 c =>
      have hc : c = 0 := hz c (by simp)
      left; exact ⟨rfl, by rw [hc]; rfl⟩
    | ih2 c z' _ ih =>
      have hc : c = 0 := hz c (by simp)
      have hlen2 : 2 ≤ (FreeSemigroup.of c * z').length := by
        simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of]
        have : 1 ≤ z'.length := Nat.succ_le_succ (Nat.zero_le _)
        omega
      rcases ih (fun x hx ↦ hz x (by simp [hx])) with ⟨_, h1⟩ | ⟨_, h2⟩
      · right; exact ⟨hlen2, by rw [map_mul, hc, h1]; rfl⟩
      · right; exact ⟨hlen2, by rw [map_mul, h2, mul_zero]⟩
  rcases hev w h0 with ⟨h1, _⟩ | ⟨_, hzero⟩
  · omega
  · exact hzero

/-- **Example `ex:brandt` part 1** (`main.tex:424-425`): `(a^i)_{i ≥ 1}` is an infinite antichain
for `leSigma brandtPlusHom`. -/
theorem brandtPlus_antichain (i j : ℕ) (hne : i ≠ j) :
    ¬leSigma brandtPlusHom (List.replicate (i + 1) (0 : Fin 2))
      (List.replicate (j + 1) (0 : Fin 2)) := by
  intro hle
  have hlen_le : i + 1 ≤ j + 1 := by
    simpa [List.length_replicate] using leSigma_length_le hle
  have hlt : i + 1 < j + 1 := by omega
  have hdecomp : ∀ (m : ℕ) (L : List (Fin 2)),
      leSigma brandtPlusHom (List.replicate m 0) L → (∀ x ∈ L, x = 0) → L.length ≤ m := by
    intro m
    induction m with
    | zero =>
      intro L hL _
      rw [List.replicate_zero, leSigma_nil_left] at hL
      simp [hL]
    | succ m ihm =>
      intro L hL hL0
      rw [List.replicate_succ, show (0 : Fin 2) :: List.replicate m 0 = [0] ++ List.replicate m 0
        from rfl, leSigma_append_left_iff] at hL
      obtain ⟨x, y, rfl, hx, hy⟩ := hL
      have hx0 : ∀ c ∈ x, c = 0 := fun c hc ↦ hL0 c (List.mem_append_left y hc)
      have hy0 : ∀ c ∈ y, c = 0 := fun c hc ↦ hL0 c (List.mem_append_right x hc)
      have hylen : y.length ≤ m := ihm y hy hy0
      have hx_len : x.length ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ x.length := by omega
        have hx_ne : x ≠ [] := fun hnil ↦ by simp [hnil] at hge2
        let wx : FreeSemigroup (Fin 2) := ofList x hx_ne
        have hwx_eq : toList wx = x := toList_ofList x hx_ne
        have hwx_len : 2 ≤ wx.length := by rw [← length_toList, hwx_eq]; exact hge2
        have hwx_zero : brandtPlusHom wx = (0 : BrandtB2Plus) :=
          brandtPlusHom_all_zero_ge_two wx (hwx_eq ▸ hx0) hwx_len
        have hle_a : toBrandtPlus .a ≤ (0 : BrandtB2Plus) := by
          have hmap := leSigma_map_le (u := FreeSemigroup.of 0) (v := wx)
            (by simpa [hwx_eq] using hx)
          change toBrandtPlus .a ≤ brandtPlusHom wx at hmap
          rwa [hwx_zero] at hmap
        exact absurd hle_a (by decide)
      rw [List.length_append]
      omega
  have hle_back := hdecomp (i + 1) (List.replicate (j + 1) 0) hle
    (fun c hc ↦ List.eq_of_mem_replicate hc)
  rw [List.length_replicate] at hle_back
  omega

/-- `leSigma brandtPlusHom` is not a WQO (`main.tex:425`). -/
theorem not_wellQuasiOrdered_leSigma_brandtPlusHom :
    ¬WellQuasiOrdered (leSigma brandtPlusHom) := by
  intro hwqo
  obtain ⟨i, j, hij, hle⟩ := hwqo (fun k ↦ List.replicate (k + 1) (0 : Fin 2))
  exact brandtPlus_antichain i j (Nat.ne_of_lt hij) hle

/-- `B_2^+` is not congenial (`main.tex:425`). -/
theorem brandtPlus_not_isCongenial : ¬IsCongenial BrandtB2Plus := fun hcong ↦
  not_wellQuasiOrdered_leSigma_brandtPlusHom (hcong.wellQuasiOrdered_leSigma brandtPlusHom)

/-- **Case-1 counterexample to literal Proposition `p:bucher` (3)** (`main.tex:314`): allowing the
empty word `w = ε` in `L'_σ = { a w | a ∈ A, w ∈ A^*, a ≤_σ a w }` yields an unavoidable language
even on the non-congenial semigroup `B_2^+`. -/
theorem bucher_literal_oneside_counterexample :
    IsUnavoidable (oneSidedLangWithEmpty brandtPlusHom) ∧
      ¬WellQuasiOrdered (leSigma brandtPlusHom) :=
  ⟨isUnavoidable_oneSidedLangWithEmpty brandtPlusHom,
    not_wellQuasiOrdered_leSigma_brandtPlusHom⟩

/-- `B_2^-` lies in `0-CS^-` (`IsZeroSimpleTopOrder BrandtB2Minus`). -/
theorem isZeroSimpleTopOrder_brandtB2Minus : IsZeroSimpleTopOrder BrandtB2Minus := by
  rw [isZeroSimpleTopOrder_iff]
  exact ⟨isZeroSimple_brandtB2, fun _ ↦ Or.inr rfl, fun _ _ h ↦ h⟩

/-- **Example `ex:brandt` part 2** (`main.tex:426-428`): `B_2^-` is congenial (via Proposition
`prop:nulajed`). -/
theorem brandtMinus_isCongenial : IsCongenial BrandtB2Minus :=
  isCongenial_of_zeroSimpleTopOrder isZeroSimpleTopOrder_brandtB2Minus

/-- Explicit unavoidable 3-word subset `{a^2, aba, b^2} ⊆ L_σ` for `B_2^-` (`main.tex:427-428`). -/
theorem brandtMinus_three_words_subset_twoSidedLang :
    ({ [(0 : Fin 2), 0], [0, 1, 0], [1, 1] } : Set (List (Fin 2))) ⊆
      twoSidedLang brandtMinusHom := by
  intro w hw
  rw [mem_twoSidedLang_iff]
  rcases hw with rfl | rfl | rfl
  · refine ⟨FreeSemigroup.of 0 * FreeSemigroup.of 0, le_rfl, rfl, rfl, Or.inr rfl⟩
  · refine ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0, by decide, rfl, rfl,
      Or.inl rfl⟩
  · refine ⟨FreeSemigroup.of 1 * FreeSemigroup.of 1, le_rfl, rfl, rfl, Or.inr rfl⟩

/-- The 3-word language `{a^2, aba, b^2}` is unavoidable over `{a, b}` (`main.tex:428`). -/
theorem isUnavoidable_brandtMinus_three_words :
    IsUnavoidable ({ [(0 : Fin 2), 0], [0, 1, 0], [1, 1] } : Set (List (Fin 2))) := by
  rw [isUnavoidable_iff]
  intro v
  have hextract2 : ∀ k : ℕ, v.extract k (k + 2) = [v k, v (k + 1)] := by
    intro k
    apply List.ext_getElem
    · simp [Cslib.ωSequence.extract_eq_drop_take]
    · intro t ht₁ ht₂
      simp only [List.length_cons, List.length_nil] at ht₂
      have hq : (v.extract k (k + 2))[t]? = some (v (k + t)) := by
        simp only [Cslib.ωSequence.extract_eq_drop_take, Nat.add_sub_cancel_left]
        rw [Cslib.ωSequence.getElem?_take (k := t) (by omega)]
        change some (v (t + k)) = _
        rw [Nat.add_comm]
      rw [List.getElem?_eq_getElem ht₁, Option.some.injEq] at hq
      rw [hq]
      interval_cases t <;> simp
  have hextract3 : ∀ k : ℕ, v.extract k (k + 3) = [v k, v (k + 1), v (k + 2)] := by
    intro k
    apply List.ext_getElem
    · simp [Cslib.ωSequence.extract_eq_drop_take]
    · intro t ht₁ ht₂
      simp only [List.length_cons, List.length_nil] at ht₂
      have hq : (v.extract k (k + 3))[t]? = some (v (k + t)) := by
        simp only [Cslib.ωSequence.extract_eq_drop_take, Nat.add_sub_cancel_left]
        rw [Cslib.ωSequence.getElem?_take (k := t) (by omega)]
        change some (v (t + k)) = _
        rw [Nat.add_comm]
      rw [List.getElem?_eq_getElem ht₁, Option.some.injEq] at hq
      rw [hq]
      interval_cases t <;> simp
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hfac2 : ∀ (k : ℕ) (a b : Fin 2), v k = a → v (k + 1) = b →
      IsFactorOfOmega [a, b] v := fun k a b ha hb ↦
    (isFactorOfOmega_iff _ _).mpr ⟨k, by
      change v.extract k (k + 2) = [a, b]
      rw [hextract2 k, ha, hb]⟩
  have hfac3 : ∀ (k : ℕ) (a b c : Fin 2), v k = a → v (k + 1) = b → v (k + 2) = c →
      IsFactorOfOmega [a, b, c] v := fun k a b c ha hb hc ↦
    (isFactorOfOmega_iff _ _).mpr ⟨k, by
      change v.extract k (k + 3) = [a, b, c]
      rw [hextract3 k, ha, hb, hc]⟩
  rcases hfin2 (v 0) with hv0 | hv0 <;> rcases hfin2 (v 1) with hv1 | hv1 <;>
    rcases hfin2 (v 2) with hv2 | hv2 <;> rcases hfin2 (v 3) with hv3 | hv3
  · exact ⟨[0, 0], Or.inl rfl, hfac2 0 0 0 hv0 hv1⟩
  · exact ⟨[0, 0], Or.inl rfl, hfac2 0 0 0 hv0 hv1⟩
  · exact ⟨[0, 0], Or.inl rfl, hfac2 0 0 0 hv0 hv1⟩
  · exact ⟨[0, 0], Or.inl rfl, hfac2 0 0 0 hv0 hv1⟩
  · exact ⟨[0, 1, 0], Or.inr (Or.inl rfl), hfac3 0 0 1 0 hv0 hv1 hv2⟩
  · exact ⟨[0, 1, 0], Or.inr (Or.inl rfl), hfac3 0 0 1 0 hv0 hv1 hv2⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 1 1 1 hv1 hv2⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 1 1 1 hv1 hv2⟩
  · exact ⟨[0, 0], Or.inl rfl, hfac2 1 0 0 hv1 hv2⟩
  · exact ⟨[0, 0], Or.inl rfl, hfac2 1 0 0 hv1 hv2⟩
  · exact ⟨[0, 1, 0], Or.inr (Or.inl rfl), hfac3 1 0 1 0 hv1 hv2 hv3⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 2 1 1 hv2 hv3⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 0 1 1 hv0 hv1⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 0 1 1 hv0 hv1⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 0 1 1 hv0 hv1⟩
  · exact ⟨[1, 1], Or.inr (Or.inr rfl), hfac2 0 1 1 hv0 hv1⟩

/-- Compatibility with Proposition `prop:inverse`: the anti-natural order on the inverse semigroup
`BrandtB2` coincides with the `B_2^-` order (`0` top over the antichain `{a, b, ab, ba}`). -/
theorem antiNatural_brandtB2_le_iff (x y : BrandtB2) :
    (toAntiNatural x ≤ toAntiNatural y) ↔ (toBrandtMinus x ≤ toBrandtMinus y) := by
  constructor
  · rintro ⟨e, he, hxy⟩
    change y = e * x at hxy
    have he' : e * e = e := he.eq
    cases e <;> cases x <;> cases y <;>
      first | exact Or.inl rfl | exact Or.inr rfl |
        exact absurd he' (by decide) | exact absurd hxy (by decide)
  · intro h
    rcases h with hxy | hy0
    · have : x = y := hxy
      subst this
      exact le_rfl
    · have : y = .zero := hy0
      subst this
      exact ⟨.zero, rfl, rfl⟩

end BrandtB2

/-! ### Appendix Automaton Example (`fig:my_label2`, `main.tex:993-1033`) -/

section BrandtAutomatonExample

/-- **Appendix Example (`main.tex:1006`)**: the automaton `A_σ` for `σ : {a, b}^+ → B_2^+` has
exact state count `3 + 2 * (2^9 - 1) = 1025`. -/
theorem card_automatonState_brandtPlusHom :
    Nat.card (AutomatonState brandtPlusHom) = 1025 := by
  have hbad : ∀ (s : BrandtB2Plus) (x y : Fin 2),
      (s, x, y) ∈ badTriples brandtPlusHom ↔
        (x = 0 ∧ y = 0 ∧ s = toBrandtPlus .a) ∨ (x = 1 ∧ y = 1 ∧ s = toBrandtPlus .b) := by
    intro s x y
    rw [mem_badTriples_iff]
    change (x = y ∧ (brandtPlusHom (FreeSemigroup.of x) = s ∨
      brandtPlusHom (FreeSemigroup.of x) = toBrandtPlus .zero)) ↔ _
    fin_cases x <;> fin_cases y <;> cases s <;> simp [brandtPlusHom, toBrandtPlus]
  classical
  have : Finite (AutomatonState brandtPlusHom) :=
    finite_automatonStateFor (badTriples brandtPlusHom)
  have : Fintype (AutomatonState brandtPlusHom) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hcard := card_automatonStateFor_eq (A := Fin 2) (S := BrandtB2Plus)
    (F := badTriples brandtPlusHom)
  change Fintype.card (AutomatonStateFor (Fin 2) BrandtB2Plus (badTriples brandtPlusHom)) = 1025
  rw [hcard]
  have hcount0 :
      Fintype.card { p : BrandtB2Plus × Fin 2 //
        (p.1, p.2, (0 : Fin 2)) ∉ badTriples brandtPlusHom } = 9 := by
    rw [Fintype.card_subtype]
    have hfilt :
        (Finset.univ.filter fun p : BrandtB2Plus × Fin 2 ↦
          (p.1, p.2, (0 : Fin 2)) ∉ badTriples brandtPlusHom) =
        Finset.univ.filter (fun p : BrandtB2Plus × Fin 2 ↦
          ¬(p.1 = toBrandtPlus .a ∧ p.2 = 0)) := by
      ext ⟨s, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad]
      fin_cases x <;> cases s <;> simp
    rw [hfilt]
    decide
  have hcount1 :
      Fintype.card { p : BrandtB2Plus × Fin 2 //
        (p.1, p.2, (1 : Fin 2)) ∉ badTriples brandtPlusHom } = 9 := by
    rw [Fintype.card_subtype]
    have hfilt :
        (Finset.univ.filter fun p : BrandtB2Plus × Fin 2 ↦
          (p.1, p.2, (1 : Fin 2)) ∉ badTriples brandtPlusHom) =
        Finset.univ.filter (fun p : BrandtB2Plus × Fin 2 ↦
          ¬(p.1 = toBrandtPlus .b ∧ p.2 = 1)) := by
      ext ⟨s, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad]
      fin_cases x <;> cases s <;> simp
    rw [hfilt]
    decide
  rw [Fin.sum_univ_two, hcount0, hcount1]
  decide

/-- Every triple `(σ(u), first u, last u)` coming from a word `u ∈ {a, b}^+` avoiding
`L_σ` for `B_2^+` lies in `M_a = {(0,a,a), (0,b,a), (ba,b,a)}` or
`M_b = {(0,a,b), (0,b,b), (ab,a,b)}` (`main.tex:1009-1013`). -/
theorem brandtPlus_reachable_triples_subset (u : FreeSemigroup (Fin 2))
    (havoid : (brandtPlusHom u, firstLetter u, lastLetter u) ∉ badTriples brandtPlusHom) :
    (lastLetter u = 0 ∧
      (brandtPlusHom u, firstLetter u, lastLetter u) ∈
        ({((0 : BrandtB2Plus), (0 : Fin 2), 0), (0, 1, 0), (toBrandtPlus .ba, 1, 0)} :
          Finset (BrandtB2Plus × Fin 2 × Fin 2))) ∨
    (lastLetter u = 1 ∧
      (brandtPlusHom u, firstLetter u, lastLetter u) ∈
        ({((0 : BrandtB2Plus), (0 : Fin 2), 1), (0, 1, 1), (toBrandtPlus .ab, 0, 1)} :
          Finset (BrandtB2Plus × Fin 2 × Fin 2))) := by
  have hev_fl : ∀ w : FreeSemigroup (Fin 2),
      (brandtPlusHom w = toBrandtPlus .a → firstLetter w = 0 ∧ lastLetter w = 0) ∧
      (brandtPlusHom w = toBrandtPlus .b → firstLetter w = 1 ∧ lastLetter w = 1) ∧
      (brandtPlusHom w = toBrandtPlus .ab → firstLetter w = 0 ∧ lastLetter w = 1) ∧
      (brandtPlusHom w = toBrandtPlus .ba → firstLetter w = 1 ∧ lastLetter w = 0) := by
    intro w
    induction w using FreeSemigroup.recOnMul with
    | ih1 c =>
      fin_cases c <;> simp [brandtPlusHom, toBrandtPlus]
    | ih2 c w' _ ih =>
      obtain ⟨ha, hb, hab, hba⟩ := ih
      rw [map_mul, firstLetter_mul, firstLetter_of, lastLetter_mul]
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases hc with rfl | rfl
      · change (toBrandtPlus .a * brandtPlusHom w' = toBrandtPlus .a → _) ∧
            (toBrandtPlus .a * brandtPlusHom w' = toBrandtPlus .b → _) ∧
            (toBrandtPlus .a * brandtPlusHom w' = toBrandtPlus .ab → _) ∧
            (toBrandtPlus .a * brandtPlusHom w' = toBrandtPlus .ba → _)
        cases h : brandtPlusHom w' with
        | a =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | b =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun _ ↦ ⟨rfl, (hb h).2⟩, fun h1 ↦ absurd h1 (by decide)⟩
        | ab =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | ba =>
          exact ⟨fun _ ↦ ⟨rfl, (hba h).2⟩, fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | zero =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
      · change (toBrandtPlus .b * brandtPlusHom w' = toBrandtPlus .a → _) ∧
            (toBrandtPlus .b * brandtPlusHom w' = toBrandtPlus .b → _) ∧
            (toBrandtPlus .b * brandtPlusHom w' = toBrandtPlus .ab → _) ∧
            (toBrandtPlus .b * brandtPlusHom w' = toBrandtPlus .ba → _)
        cases h : brandtPlusHom w' with
        | a =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun _ ↦ ⟨rfl, (ha h).2⟩⟩
        | b =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | ab =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun _ ↦ ⟨rfl, (hab h).2⟩,
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | ba =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
        | zero =>
          exact ⟨fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide),
            fun h1 ↦ absurd h1 (by decide), fun h1 ↦ absurd h1 (by decide)⟩
  have hspec := hev_fl u
  rw [mem_badTriples_iff] at havoid
  cases hev : brandtPlusHom u with
  | a =>
    have ⟨hf, hl⟩ := hspec.1 hev
    exfalso
    apply havoid
    refine ⟨hf.trans hl.symm, ?_⟩
    rw [hf, hev]; exact le_rfl
  | b =>
    have ⟨hf, hl⟩ := hspec.2.1 hev
    exfalso
    apply havoid
    refine ⟨hf.trans hl.symm, ?_⟩
    rw [hf, hev]; exact le_rfl
  | ab =>
    have ⟨hf, hl⟩ := hspec.2.2.1 hev
    right; exact ⟨hl, by simp [hf, hl, toBrandtPlus]⟩
  | ba =>
    have ⟨hf, hl⟩ := hspec.2.2.2 hev
    left; exact ⟨hl, by simp [hf, hl, toBrandtPlus]⟩
  | zero =>
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 (firstLetter u) with hf | hf <;> rcases hfin2 (lastLetter u) with hl | hl
    · left; refine ⟨hl, ?_⟩
      simp only [hf, hl, Finset.mem_insert, Finset.mem_singleton]; left; rfl
    · right; refine ⟨hl, ?_⟩
      simp only [hf, hl, Finset.mem_insert, Finset.mem_singleton]; left; rfl
    · left; refine ⟨hl, ?_⟩
      simp only [hf, hl, Finset.mem_insert, Finset.mem_singleton]; right; left; rfl
    · right; refine ⟨hl, ?_⟩
      simp only [hf, hl, Finset.mem_insert, Finset.mem_singleton]; right; left; rfl

/-- **Appendix Example (`main.tex:1013`)**: the number of reachable states in `A_σ` for `B_2^+`
is at most `3 + 2 * (2^3 - 1) = 17`. -/
theorem card_reachable_brandtPlusHom_le :
    Nat.card { q : AutomatonState brandtPlusHom //
      IsReachableStateFor brandtPlusHom (badTriples brandtPlusHom) q } ≤ 17 := by
  classical
  have : Finite (AutomatonState brandtPlusHom) :=
    finite_automatonStateFor (badTriples brandtPlusHom)
  have : Fintype (AutomatonState brandtPlusHom) := Fintype.ofFinite _
  let Ma : Finset (BrandtB2Plus × Fin 2 × Fin 2) :=
    {((0 : BrandtB2Plus), (0 : Fin 2), 0), (0, 1, 0), (toBrandtPlus .ba, 1, 0)}
  let Mb : Finset (BrandtB2Plus × Fin 2 × Fin 2) :=
    {((0 : BrandtB2Plus), (0 : Fin 2), 1), (0, 1, 1), (toBrandtPlus .ab, 0, 1)}
  let allowed : Finset (AutomatonState brandtPlusHom) :=
    Finset.univ.filter fun q ↦
      match q with
      | .init | .letter _ => True
      | .coherent M _ _ _ _ => (∀ t ∈ M, t ∈ Ma) ∨ (∀ t ∈ M, t ∈ Mb)
  have hsub : ∀ q : AutomatonState brandtPlusHom,
      IsReachableStateFor brandtPlusHom (badTriples brandtPlusHom) q → q ∈ allowed := by
    intro q hq
    rw [isReachableStateFor_iff] at hq
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
    cases q with
    | init => trivial
    | letter _ => trivial
    | coherent M c hne hdisj hcoh =>
      obtain ⟨l, hl⟩ := hq
      cases l with
      | nil =>
        rw [runListFor_nil] at hl
        cases hl
      | cons a₀ tl =>
        cases tl with
        | nil =>
          rw [runListFor_singleton, stepFor_init] at hl
          cases hl
        | cons a₁ tl' =>
          let w : FreeSemigroup (Fin 2) := ofList (a₀ :: a₁ :: tl') (List.cons_ne_nil _ _)
          have hw_len : 2 ≤ w.length := by
            rw [← length_toList, toList_ofList]
            simp
          have hw_run : automatonRun brandtPlusHom .init w =
              some (.coherent M c hne hdisj hcoh) := by
            rw [automatonRun_eq_runFor, runFor_eq_runListFor]
            simpa [w, toList_ofList] using hl
          have hdisj_fac : Disjoint (facSigma brandtPlusHom w) (badTriples brandtPlusHom) :=
            (automatonRun_isSome_iff_disjoint_facSigma brandtPlusHom w).mp
              (Option.isSome_iff_exists.mpr ⟨_, hw_run⟩)
          have hMeq : M = sufSigma brandtPlusHom w := by
            have h1 := automatonRun_eq_some_sufSigma brandtPlusHom hw_len hw_run
            rwa [stateSubset_coherent] at h1
          have hlast : lastLetter w = 0 ∨ lastLetter w = 1 := by
            have := (lastLetter w).isLt; omega
          rcases hlast with hl0 | hl1
          · left
            intro t ht
            rw [hMeq, mem_sufSigma_iff] at ht
            obtain ⟨z, hz_suf, rfl⟩ := ht
            have hz_last : lastLetter z = 0 :=
              (lastLetter_eq_of_mem_nonLetterSuffixes hz_suf).trans hl0
            have hz_not_bad :
                (brandtPlusHom z, firstLetter z, lastLetter z) ∉ badTriples brandtPlusHom := by
              have hmem_fac : (brandtPlusHom z, firstLetter z, lastLetter z) ∈
                  facSigma brandtPlusHom w :=
                (mem_facSigma_iff _ _ _).mpr
                  ⟨z, nonLetterSuffixes_subset_nonLetterFactors w hz_suf, rfl⟩
              exact Set.disjoint_left.mp hdisj_fac hmem_fac
            rcases brandtPlus_reachable_triples_subset z hz_not_bad with ⟨_, hM⟩ | ⟨h1, _⟩
            · exact hM
            · rw [hz_last] at h1; exact absurd h1 (by decide)
          · right
            intro t ht
            rw [hMeq, mem_sufSigma_iff] at ht
            obtain ⟨z, hz_suf, rfl⟩ := ht
            have hz_last : lastLetter z = 1 :=
              (lastLetter_eq_of_mem_nonLetterSuffixes hz_suf).trans hl1
            have hz_not_bad :
                (brandtPlusHom z, firstLetter z, lastLetter z) ∉ badTriples brandtPlusHom := by
              have hmem_fac : (brandtPlusHom z, firstLetter z, lastLetter z) ∈
                  facSigma brandtPlusHom w :=
                (mem_facSigma_iff _ _ _).mpr
                  ⟨z, nonLetterSuffixes_subset_nonLetterFactors w hz_suf, rfl⟩
              exact Set.disjoint_left.mp hdisj_fac hmem_fac
            rcases brandtPlus_reachable_triples_subset z hz_not_bad with ⟨h0, _⟩ | ⟨_, hM⟩
            · rw [hz_last] at h0; exact absurd h0 (by decide)
            · exact hM
  have hcard_allowed : allowed.card ≤ 17 := by
    let toSum : AutomatonState brandtPlusHom →
        Unit ⊕ Fin 2 ⊕ { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Ma ∧ S.Nonempty } ⊕
          { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Mb ∧ S.Nonempty } := fun q ↦
      match q with
      | .init => Sum.inl ()
      | .letter a => Sum.inr (Sum.inl a)
      | .coherent M _ hne _ _ =>
        if h : ∀ t ∈ M, t ∈ Ma then
          Sum.inr (Sum.inr (Sum.inl ⟨Finset.univ.filter (· ∈ M),
            fun t ht ↦ h t (by simpa using ht),
            by obtain ⟨t, ht⟩ := hne; exact ⟨t, by simpa using ht⟩⟩))
        else if h' : ∀ t ∈ M, t ∈ Mb then
          Sum.inr (Sum.inr (Sum.inr ⟨Finset.univ.filter (· ∈ M),
            fun t ht ↦ h' t (by simpa using ht),
            by obtain ⟨t, ht⟩ := hne; exact ⟨t, by simpa using ht⟩⟩))
        else Sum.inl ()
    have htoSum_coh : ∀ (M : Set _) (a : Fin 2) (hne hdisj hcoh),
        ((∀ t ∈ M, t ∈ Ma) ∨ (∀ t ∈ M, t ∈ Mb)) →
        (∃ S, toSum (.coherent M a hne hdisj hcoh) = Sum.inr (Sum.inr (Sum.inl S)) ∧
          S.val = Finset.univ.filter (· ∈ M)) ∨
        (∃ S, toSum (.coherent M a hne hdisj hcoh) = Sum.inr (Sum.inr (Sum.inr S)) ∧
          S.val = Finset.univ.filter (· ∈ M)) := by
      intro M a hne hdisj hcoh hmem
      dsimp only [toSum]
      by_cases ha : ∀ t ∈ M, t ∈ Ma
      · left; exact ⟨_, dite_eq_left_of_eq_true (eq_true ha), rfl⟩
      · have hb : ∀ t ∈ M, t ∈ Mb := hmem.resolve_left ha
        right
        exact ⟨_, (dite_eq_right_of_eq_false (eq_false ha)).trans
          (dite_eq_left_of_eq_true (eq_true hb)), rfl⟩
    have hinj : Set.InjOn toSum (allowed : Set (AutomatonState brandtPlusHom)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      cases q₁ <;> cases q₂
      · rfl
      · dsimp only [toSum] at heq; cases heq
      · rename_i M a hne hdisj hcoh
        rcases htoSum_coh M a hne hdisj hcoh hq₂ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          rw [h] at heq <;> cases heq
      · dsimp only [toSum] at heq; cases heq
      · dsimp only [toSum] at heq; injection heq with h1; injection h1 with h2; exact congrArg _ h2
      · rename_i _ M a hne hdisj hcoh
        rcases htoSum_coh M a hne hdisj hcoh hq₂ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          rw [h] at heq <;> cases heq
      · rename_i M a hne hdisj hcoh
        rcases htoSum_coh M a hne hdisj hcoh hq₁ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          rw [h] at heq <;> cases heq
      · rename_i M a hne hdisj hcoh _
        rcases htoSum_coh M a hne hdisj hcoh hq₁ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          rw [h] at heq <;> cases heq
      · rename_i M₁ a₁ n₁ d₁ c₁ M₂ a₂ n₂ d₂ c₂
        rcases htoSum_coh M₁ a₁ n₁ d₁ c₁ hq₁ with ⟨S₁, h₁, hs₁⟩ | ⟨S₁, h₁, hs₁⟩ <;>
        rcases htoSum_coh M₂ a₂ n₂ d₂ c₂ hq₂ with ⟨S₂, h₂, hs₂⟩ | ⟨S₂, h₂, hs₂⟩
        · rw [h₁, h₂] at heq
          injection heq with e1; injection e1 with e2; injection e2 with e3
          have hset : Finset.univ.filter (· ∈ M₁) = Finset.univ.filter (· ∈ M₂) := by
            rw [← hs₁, ← hs₂, e3]
          rw [coherent_eq_iff]; ext t; simpa using Finset.ext_iff.mp hset t
        · rw [h₁, h₂] at heq; cases heq
        · rw [h₁, h₂] at heq; cases heq
        · rw [h₁, h₂] at heq
          injection heq with e1; injection e1 with e2; injection e2 with e3
          have hset : Finset.univ.filter (· ∈ M₁) = Finset.univ.filter (· ∈ M₂) := by
            rw [← hs₁, ← hs₂, e3]
          rw [coherent_eq_iff]; ext t; simpa using Finset.ext_iff.mp hset t
    have hle_sum : allowed.card ≤ Fintype.card
        (Unit ⊕ Fin 2 ⊕ { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Ma ∧ S.Nonempty } ⊕
          { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Mb ∧ S.Nonempty }) := by
      have := Finset.card_image_of_injOn hinj
      rw [← this]
      exact Finset.card_le_univ _
    have hcard_sub : ∀ T : Finset (BrandtB2Plus × Fin 2 × Fin 2), T.card = 3 →
        Fintype.card { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ T ∧ S.Nonempty } = 7 := by
      intro T hT
      have hpow : (T.powerset.erase ∅).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset T)),
          Finset.card_powerset, hT]
        decide
      rw [← hpow, Fintype.card_subtype]
      congr 1
      ext S
      simp [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]
    have hMa : Ma.card = 3 := by decide
    have hMb : Mb.card = 3 := by decide
    have hsum_card : Fintype.card
        (Unit ⊕ Fin 2 ⊕ { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Ma ∧ S.Nonempty } ⊕
          { S : Finset (BrandtB2Plus × Fin 2 × Fin 2) // S ⊆ Mb ∧ S.Nonempty }) = 17 := by
      simp [Fintype.card_sum, hcard_sub Ma hMa, hcard_sub Mb hMb]
    omega
  have hreach_le : Nat.card { q : AutomatonState brandtPlusHom //
      IsReachableStateFor brandtPlusHom (badTriples brandtPlusHom) q } ≤ allowed.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro q hq
    exact hsub q (by simpa using hq)
  exact le_trans hreach_le hcard_allowed

end BrandtAutomatonExample

/-! ### Non-Degenerate Witness for Equality-Ordered Chains of Simple Semigroups -/

section ChainOfSimpleWitness

/-- Two-element semilattice `(Bool, and)` ordered by equality, providing a non-degenerate witness
for `IsChainOfSimple`, `SatisfiesPolstar`, and
`satisfiesPolstar_iff_isChainOfSimple_of_eq_order`. -/
inductive TwoChain : Type
  | bot | top
  deriving DecidableEq, Repr

instance instFintypeTwoChain : Fintype TwoChain :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .top else .bot
      invFun := fun | .bot => false | .top => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instSemigroupTwoChain : Semigroup TwoChain where
  mul
    | .top, .top => .top
    | _, _ => .bot
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance instPartialOrderTwoChain : PartialOrder TwoChain where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := h1

instance instMulLeftMonoTwoChain : MulLeftMono TwoChain where
  elim := by rintro u x y rfl; rfl

instance instMulRightMonoTwoChain : MulRightMono TwoChain where
  elim := by rintro u x y rfl; rfl

/-- `TwoChain` is a nontrivial equality-ordered chain of simple semigroups, hence satisfies
`(polstar)` and is congenial. -/
theorem twoChain_isChainOfSimple_and_congenial :
    Nontrivial TwoChain ∧ IsChainOfSimple TwoChain ∧ SatisfiesPolstar TwoChain ∧
      IsCongenial TwoChain := by
  have hchain : IsChainOfSimple TwoChain := by
    rw [isChainOfSimple_iff]
    intro s t
    cases s <;> cases t
    · exact Or.inl (greenJ_refl TwoChain.bot)
    · exact Or.inl (greenJ_refl TwoChain.bot)
    · exact Or.inr (greenJ_refl TwoChain.bot)
    · exact Or.inl (greenJ_refl TwoChain.top)
  have hpol : SatisfiesPolstar TwoChain :=
    (satisfiesPolstar_iff_isChainOfSimple_of_eq_order (S := TwoChain) (fun _ _ h ↦ h)).mpr hchain
  exact ⟨⟨.bot, .top, by decide⟩, hchain, hpol, isCongenial_of_satisfiesPolstar hpol⟩

end ChainOfSimpleWitness

end Papers.arxiv_2203_06535
