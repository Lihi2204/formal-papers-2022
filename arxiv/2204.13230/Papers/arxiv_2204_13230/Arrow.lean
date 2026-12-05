module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's Theorem,
   voting theory, and the traveling salesperson problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.VotingBorda

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arrow's Impossibility Theorem, Strongly Transitive Positive Theorem, and IIIA

Formalizes weak orders, social welfare axioms (Weak Pareto, IIA, non-dictatorship), Footnote 1
pairwise-rule characterization of IIA and plurality counterexample, Arrow's Impossibility Theorem
($n \ge 3$, $N \ge 1$) under standard Lean axioms, the positive Arrow theorem on $\mathbb{ST}_A^n$
for pairwise majority and Borda Count, and Section 4 Intensity of IIA (IIIA).

## Main declarations

* `Papers.arxiv_2204_13230.IsWeakOrder`, `Papers.arxiv_2204_13230.strictOfWeak`,
  `Papers.arxiv_2204_13230.SatisfiesWeakPareto`, `Papers.arxiv_2204_13230.SatisfiesIIA`,
  `Papers.arxiv_2204_13230.IsDictator`, `Papers.arxiv_2204_13230.SatisfiesWeakParetoOn`,
  `Papers.arxiv_2204_13230.SatisfiesIIAOn`, `Papers.arxiv_2204_13230.IsDictatorOn`.
* `Papers.arxiv_2204_13230.satisfiesIIA_iff_exists_pairRule`,
  `Papers.arxiv_2204_13230.pluralityScore`, `Papers.arxiv_2204_13230.pluralityWeakOrder`,
  `Papers.arxiv_2204_13230.plurality_not_satisfiesIIA`,
  `Papers.arxiv_2204_13230.arrow_impossibility`.
* `Papers.arxiv_2204_13230.pairWeakOrder`, `Papers.arxiv_2204_13230.bordaWeakOrder`,
  `Papers.arxiv_2204_13230.pairWeakOrder_satisfies_arrow_positive_on_st`,
  `Papers.arxiv_2204_13230.bordaWeakOrder_satisfies_arrow_positive_on_st`.
* `Papers.arxiv_2204_13230.iiiaBallotVec`, `Papers.arxiv_2204_13230.iiiaProfileVec`,
  `Papers.arxiv_2204_13230.iiiaProfileVec_eq_nsmul_stProj`,
  `Papers.arxiv_2204_13230.asymEntry_iiiaProfileVec_introProfile70_values`,
  `Papers.arxiv_2204_13230.SatisfiesIIIA`,
  `Papers.arxiv_2204_13230.bordaWeakOrder_satisfies_iiia_arrow_positive`.

## Source correspondence

* Section 1.1 & Footnote 1 (`main.tex`, L46–57):
  `IsWeakOrder`, `SatisfiesIIA`, `satisfiesIIA_iff_exists_pairRule`, `plurality_not_satisfiesIIA`,
  `arrow_impossibility`.
* Section 2.1 (L209–213, Theorem L250–251): `pairWeakOrder`, `bordaWeakOrder`,
  `pairWeakOrder_satisfies_arrow_positive_on_st`,
  `bordaWeakOrder_satisfies_arrow_positive_on_st`.
* Section 4 (L786–791): `iiiaBallotVec`, `iiiaProfileVec`, `iiiaProfileVec_eq_nsmul_stProj`,
  `asymEntry_iiiaProfileVec_introProfile70_values`, `SatisfiesIIIA`,
  `bordaWeakOrder_satisfies_iiia_arrow_positive`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

private theorem ite_true_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_false_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hm => absurd hm h

/-! ### 1. Weak Orders and Social Welfare Axioms -/

/-- A weak order (total preorder) on `Fin n`: total (`R i j ∨ R j i`) and transitive. -/
structure IsWeakOrder {n : ℕ} (R : Fin n → Fin n → Prop) : Prop where
  /-- Totality of the weak preference relation. -/
  total : ∀ i j : Fin n, R i j ∨ R j i
  /-- Transitivity of the weak preference relation. -/
  trans : ∀ i j k : Fin n, R i j → R j k → R i k

/-- Reflexivity follows from totality of a weak order. -/
theorem IsWeakOrder.refl {n : ℕ} {R : Fin n → Fin n → Prop} (hR : IsWeakOrder R) (i : Fin n) :
    R i i := (hR.total i i).elim id id

/-- The strict part `R i j ∧ ¬ R j i` induced by a weak preference relation `R`. -/
def strictOfWeak {n : ℕ} (R : Fin n → Fin n → Prop) (i j : Fin n) : Prop := R i j ∧ ¬ R j i

theorem strictOfWeak_def {n : ℕ} (R : Fin n → Fin n → Prop) (i j : Fin n) :
    strictOfWeak R i j ↔ R i j ∧ ¬ R j i := Iff.rfl

@[simp]
theorem not_strictOfWeak_self {n : ℕ} (R : Fin n → Fin n → Prop) (i : Fin n) :
    ¬ strictOfWeak R i i := fun ⟨h1, h2⟩ => h2 h1

theorem IsWeakOrder.strict_trans {n : ℕ} {R : Fin n → Fin n → Prop} (hR : IsWeakOrder R)
    {i j k : Fin n} (hij : strictOfWeak R i j) (hjk : strictOfWeak R j k) :
    strictOfWeak R i k :=
  ⟨hR.trans i j k hij.1 hjk.1, fun hki => hij.2 (hR.trans j k i hjk.1 hki)⟩

theorem IsWeakOrder.strict_of_strict_of_weak {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : IsWeakOrder R) {i j k : Fin n} (hij : strictOfWeak R i j) (hjk : R j k) :
    strictOfWeak R i k :=
  ⟨hR.trans i j k hij.1 hjk, fun hki => hij.2 (hR.trans j k i hjk hki)⟩

theorem IsWeakOrder.not_strictOfWeak_iff {n : ℕ} {R : Fin n → Fin n → Prop} (hR : IsWeakOrder R)
    (i j : Fin n) : ¬ strictOfWeak R i j ↔ R j i :=
  ⟨fun h => (hR.total i j).elim (fun hij => by_contra fun hnot => h ⟨hij, hnot⟩) id,
    fun hji hij => hij.2 hji⟩

/-- Domain-restricted Weak Pareto property on profiles satisfying `D`. -/
def SatisfiesWeakParetoOn {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) : Prop :=
  ∀ P : Profile N n, D P → ∀ i j : Fin n,
    (∀ v : Fin N, ballotPrefers (P v) i j) → strictOfWeak (F P) i j

theorem satisfiesWeakParetoOn_def {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) : SatisfiesWeakParetoOn D F ↔
      ∀ P, D P → ∀ i j, (∀ v, ballotPrefers (P v) i j) → strictOfWeak (F P) i j := Iff.rfl

/-- Unrestricted Weak Pareto property for a social welfare rule `F`. -/
def SatisfiesWeakPareto {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) : Prop :=
  ∀ P : Profile N n, ∀ i j : Fin n,
    (∀ v : Fin N, ballotPrefers (P v) i j) → strictOfWeak (F P) i j

theorem satisfiesWeakPareto_def {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) :
    SatisfiesWeakPareto F ↔ ∀ P, ∀ i j,
      (∀ v, ballotPrefers (P v) i j) → strictOfWeak (F P) i j := Iff.rfl

/-- Domain-restricted Independence of Irrelevant Alternatives (IIA) on `D`. -/
def SatisfiesIIAOn {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) : Prop :=
  ∀ P P' : Profile N n, D P → D P' → ∀ i j : Fin n,
    (∀ v : Fin N, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
      (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i)

theorem satisfiesIIAOn_def {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) : SatisfiesIIAOn D F ↔ ∀ P P', D P → D P' →
      ∀ i j, (∀ v, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
        (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := Iff.rfl

/-- Unrestricted Independence of Irrelevant Alternatives (IIA) for `F`. -/
def SatisfiesIIA {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) : Prop :=
  ∀ P P' : Profile N n, ∀ i j : Fin n,
    (∀ v : Fin N, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
      (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i)

theorem satisfiesIIA_def {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) : SatisfiesIIA F ↔
    ∀ P P' i j, (∀ v, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
      (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := Iff.rfl

/-- Under weak-order outputs on `D`, `SatisfiesIIAOn D F` is equivalent to `i ≠ j`. -/
theorem satisfiesIIAOn_iff_ne {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) (hwo : ∀ P, D P → IsWeakOrder (F P)) :
    SatisfiesIIAOn D F ↔ ∀ P P', D P → D P' → ∀ i j, i ≠ j →
      (∀ v, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
        (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := by
  refine ⟨fun h P P' hP hP' i j _ => h P P' hP hP' i j, fun h P P' hP hP' i j hij => ?_⟩
  by_cases hne : i = j
  · subst hne; exact ⟨iff_of_true ((hwo P hP).refl i) ((hwo P' hP').refl i),
      iff_of_true ((hwo P hP).refl i) ((hwo P' hP').refl i)⟩
  · exact h P P' hP hP' i j hne hij

/-- Under weak-order outputs, `SatisfiesIIA F` is equivalent to `i ≠ j`. -/
theorem satisfiesIIA_iff_ne {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop)
    (hwo : ∀ P, IsWeakOrder (F P)) : SatisfiesIIA F ↔ ∀ P P' i j, i ≠ j →
      (∀ v, ballotPrefers (P v) i j ↔ ballotPrefers (P' v) i j) →
        (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := by
  refine ⟨fun h P P' i j _ => h P P' i j, fun h P P' i j hij => ?_⟩
  by_cases hne : i = j
  · subst hne; exact ⟨iff_of_true ((hwo P).refl i) ((hwo P').refl i),
      iff_of_true ((hwo P).refl i) ((hwo P').refl i)⟩
  · exact h P P' i j hne hij

/-- Voter `d` is a dictator on domain `D` if `d`'s strict preference forces social strict
preference on profiles in `D`. -/
def IsDictatorOn {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) (d : Fin N) : Prop :=
  ∀ P : Profile N n, D P → ∀ i j : Fin n, ballotPrefers (P d) i j → strictOfWeak (F P) i j

theorem isDictatorOn_def {N n : ℕ} (D : Profile N n → Prop)
    (F : Profile N n → Fin n → Fin n → Prop) (d : Fin N) : IsDictatorOn D F d ↔
      ∀ P, D P → ∀ i j, ballotPrefers (P d) i j → strictOfWeak (F P) i j := Iff.rfl

/-- Voter `d` is a dictator for `F` on the unrestricted domain of all profiles. -/
def IsDictator {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) (d : Fin N) : Prop :=
  ∀ P : Profile N n, ∀ i j : Fin n, ballotPrefers (P d) i j → strictOfWeak (F P) i j

theorem isDictator_def {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) (d : Fin N) :
    IsDictator F d ↔ ∀ P i j, ballotPrefers (P d) i j → strictOfWeak (F P) i j := Iff.rfl

/-! ### 2. Footnote 1: Independent Pairwise Rules and Plurality Counterexample -/

/-- A social welfare rule producing weak orders satisfies IIA if and only if every distinct pair's
social comparison is determined by an independent rule on the voters' pairwise `Bool` votes. -/
theorem satisfiesIIA_iff_exists_pairRule {N n : ℕ}
    (F : Profile N n → Fin n → Fin n → Prop) (hwo : ∀ P, IsWeakOrder (F P)) :
    SatisfiesIIA F ↔ ∃ g : Fin n → Fin n → (Fin N → Bool) → Prop,
      ∀ P : Profile N n, ∀ i j : Fin n, i ≠ j →
        (F P i j ↔ g i j (fun v => decide (ballotPrefers (P v) i j))) := by
  constructor
  · intro hiia
    refine ⟨fun i j b => ∃ P₀ : Profile N n,
      (∀ v : Fin N, decide (ballotPrefers (P₀ v) i j) = b v) ∧ F P₀ i j, fun P i j _ => ?_⟩
    exact ⟨fun hP => ⟨P, fun _ => rfl, hP⟩, fun ⟨P₀, hb, hP₀⟩ =>
      (hiia P₀ P i j (fun v => by simpa only [decide_eq_decide] using hb v)).1.mp hP₀⟩
  · rintro ⟨g, hg⟩; rw [satisfiesIIA_iff_ne F hwo]; intro P P' i j hij heqv
    have hfun : (fun v : Fin N => decide (ballotPrefers (P v) i j)) =
        (fun v : Fin N => decide (ballotPrefers (P' v) i j)) :=
      funext fun v => decide_eq_decide.mpr (heqv v)
    have hfun_s : (fun v : Fin N => decide (ballotPrefers (P v) j i)) =
        (fun v : Fin N => decide (ballotPrefers (P' v) j i)) := funext fun v => by
      have : ballotPrefers (P v) j i ↔ ballotPrefers (P' v) j i := by
        rw [← not_ballotPrefers_iff_of_ne (P v) hij, ← not_ballotPrefers_iff_of_ne (P' v) hij]
        exact not_congr (heqv v)
      exact decide_eq_decide.mpr this
    exact ⟨by rw [hg P i j hij, hg P' i j hij, hfun],
      by rw [hg P j i hij.symm, hg P' j i hij.symm, hfun_s]⟩

/-- Plurality score of candidate `j`: number of voters ranking `j` first (rank `0`). -/
def pluralityScore {N n : ℕ} (P : Profile N n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin N => (ballotRank (P v) j : ℕ) = 0).card

theorem pluralityScore_def {N n : ℕ} (P : Profile N n) (j : Fin n) : pluralityScore P j =
    (Finset.univ.filter fun v : Fin N => (ballotRank (P v) j : ℕ) = 0).card := by rfl

/-- Weak order induced by plurality scores: `pluralityScore P j ≤ pluralityScore P i`. -/
def pluralityWeakOrder {N n : ℕ} (P : Profile N n) (i j : Fin n) : Prop :=
  pluralityScore P j ≤ pluralityScore P i

theorem pluralityWeakOrder_def {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    pluralityWeakOrder P i j ↔ pluralityScore P j ≤ pluralityScore P i := Iff.rfl

/-- Plurality always produces a weak order. -/
theorem isWeakOrder_pluralityWeakOrder {N n : ℕ} (P : Profile N n) :
    IsWeakOrder (pluralityWeakOrder P) :=
  ⟨fun i j => Nat.le_total (pluralityScore P j) (pluralityScore P i),
    fun _ _ _ hij hjk => Nat.le_trans hjk hij⟩

private theorem ballotRank_eq_of_apply {n : ℕ} {σ : Ballot n} {r c : Fin n} (h : σ r = c) :
    ballotRank σ c = r := h ▸ ballotRank_apply σ r

private def permFin3 (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Ballot 3 where
  toFun := ![a, b, c]
  invFun x := if x = a then 0 else if x = b then 1 else 2
  left_inv x := by fin_cases x <;> simp [hab.symm, hac.symm, hbc.symm]
  right_inv x := by fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Plurality voting fails IIA on 3-voter, 3-candidate profiles. -/
theorem plurality_not_satisfiesIIA : ¬ SatisfiesIIA (pluralityWeakOrder (N := 3) (n := 3)) := by
  intro hiia
  let b012 := permFin3 0 1 2 (by decide) (by decide) (by decide)
  let b120 := permFin3 1 2 0 (by decide) (by decide) (by decide)
  let b201 := permFin3 2 0 1 (by decide) (by decide) (by decide)
  let P : Profile 3 3 := ![b012, b012, b120]; let P' : Profile 3 3 := ![b012, b201, b120]
  have r012_0 : ballotRank b012 0 = 0 := ballotRank_eq_of_apply rfl
  have r012_1 : ballotRank b012 1 = 1 := ballotRank_eq_of_apply rfl
  have r120_0 : ballotRank b120 0 = 2 := ballotRank_eq_of_apply rfl
  have r120_1 : ballotRank b120 1 = 0 := ballotRank_eq_of_apply rfl
  have r201_0 : ballotRank b201 0 = 1 := ballotRank_eq_of_apply rfl
  have r201_1 : ballotRank b201 1 = 2 := ballotRank_eq_of_apply rfl
  have hagree : ∀ v : Fin 3, ballotPrefers (P v) 0 1 ↔ ballotPrefers (P' v) 0 1 := fun v => by
    fin_cases v <;> simp [P, P', r012_0, r012_1, r120_0, r120_1, r201_0, r201_1]
  have hsP0 : pluralityScore P 0 = 2 := by
    rw [pluralityScore_def, Finset.card_filter, Fin.sum_univ_three]; simp [P, r012_0, r120_0]
  have hsP1 : pluralityScore P 1 = 1 := by
    rw [pluralityScore_def, Finset.card_filter, Fin.sum_univ_three]; simp [P, r012_1, r120_1]
  have hsP'0 : pluralityScore P' 0 = 1 := by
    rw [pluralityScore_def, Finset.card_filter, Fin.sum_univ_three]
    simp [P', r012_0, r201_0, r120_0]
  have hsP'1 : pluralityScore P' 1 = 1 := by
    rw [pluralityScore_def, Finset.card_filter, Fin.sum_univ_three]
    simp [P', r012_1, r201_1, r120_1]
  have h10 : pluralityWeakOrder P' 1 0 := by rw [pluralityWeakOrder_def, hsP'0, hsP'1]
  have hn10 : ¬ pluralityWeakOrder P 1 0 := by rw [pluralityWeakOrder_def, hsP0, hsP1]; omega
  exact hn10 ((hiia P P' 0 1 hagree).2.mpr h10)

/-! ### 3. Arrow's Impossibility Theorem -/

private def ballot3 {n : ℕ} (hn : 3 ≤ n) {x y z : Fin n}
    (_hxy : x ≠ y) (_hyz : y ≠ z) (_hxz : x ≠ z) : Ballot n :=
  let s1 := Equiv.swap ⟨0, by omega⟩ x
  let s12 := s1 * Equiv.swap ⟨1, by omega⟩ (s1.symm y)
  s12 * Equiv.swap ⟨2, by omega⟩ (s12.symm z)

private theorem ballot3_prefers {n : ℕ} (hn : 3 ≤ n) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ballotPrefers (ballot3 hn hxy hyz hxz) x y ∧ ballotPrefers (ballot3 hn hxy hyz hxz) y z ∧
      ballotPrefers (ballot3 hn hxy hyz hxz) x z := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let s1 := Equiv.swap i0 x; let s12 := s1 * Equiv.swap i1 (s1.symm y)
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hy1 : s1.symm y ≠ i0 := fun h => hxy (by simpa [s1] using congrArg s1 h : y = x).symm
  have hs12_0 : s12 i0 = x := by
    change s1 (Equiv.swap i1 (s1.symm y) i0) = x
    rw [Equiv.swap_apply_of_ne_of_ne h01 hy1.symm]; simp [s1]
  have hs12_1 : s12 i1 = y := by simp [s12, Equiv.Perm.mul_apply]
  have hz2_0 : s12.symm z ≠ i0 := fun h => hxz (by simpa [hs12_0] using congrArg s12 h : z = x).symm
  have hz2_1 : s12.symm z ≠ i1 := fun h => hyz (by simpa [hs12_1] using congrArg s12 h : z = y).symm
  have rx := ballotRank_eq_of_apply (show ballot3 hn hxy hyz hxz i0 = x by
    change (s12 * Equiv.swap i2 (s12.symm z)) i0 = x
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 hz2_0.symm, hs12_0])
  have ry := ballotRank_eq_of_apply (show ballot3 hn hxy hyz hxz i1 = y by
    change (s12 * Equiv.swap i2 (s12.symm z)) i1 = y
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 hz2_1.symm, hs12_1])
  have rz := ballotRank_eq_of_apply (show ballot3 hn hxy hyz hxz i2 = z by
    change (s12 * Equiv.swap i2 (s12.symm z)) i2 = z; simp)
  exact ⟨by rw [ballotPrefers_def, rx, ry]; change (0 : ℕ) < 1; omega,
    by rw [ballotPrefers_def, ry, rz]; change (1 : ℕ) < 2; omega,
    by rw [ballotPrefers_def, rx, rz]; change (0 : ℕ) < 2; omega⟩

private theorem exists_third_cand {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun c : Fin n => c ≠ a ∧ c ≠ b
  have hle := Finset.card_le_card (fun c _ => by
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [S, hca, hcb] :
    (Finset.univ : Finset (Fin n)) ⊆ insert a (insert b S))
  have h1 := Finset.card_insert_le a (insert b S); have h2 := Finset.card_insert_le b S
  rw [Finset.card_univ, Fintype.card_fin] at hle
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

private theorem strictOfWeak_of_iia {N n : ℕ} {F : Profile N n → Fin n → Fin n → Prop}
    (hiia : SatisfiesIIA F) {P P' : Profile N n} {a b : Fin n}
    (hagree : ∀ v : Fin N, ballotPrefers (P v) a b ↔ ballotPrefers (P' v) a b)
    (h : strictOfWeak (F P) a b) : strictOfWeak (F P') a b :=
  have heqv := hiia P P' a b hagree; ⟨heqv.1.mp h.1, fun hba => h.2 (heqv.2.mpr hba)⟩

private def AlmostDecisive {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop)
    (G : Finset (Fin N)) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ P : Profile N n, (∀ v ∈ G, ballotPrefers (P v) a b) →
    (∀ v ∉ G, ballotPrefers (P v) b a) → strictOfWeak (F P) a b

private def Decisive {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop)
    (G : Finset (Fin N)) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ P : Profile N n, (∀ v ∈ G, ballotPrefers (P v) a b) → strictOfWeak (F P) a b

private theorem almostDecisive_to_decisive_right {N n : ℕ} (hn : 3 ≤ n)
    {F : Profile N n → Fin n → Fin n → Prop}
    (hwo : ∀ P, IsWeakOrder (F P)) (hwp : SatisfiesWeakPareto F) (hiia : SatisfiesIIA F)
    {G : Finset (Fin N)} {a b c : Fin n} (had : AlmostDecisive F G a b)
    (hca : c ≠ a) (hcb : c ≠ b) : Decisive F G a c := by
  classical
  refine ⟨hca.symm, fun P hP => ?_⟩
  have hb1 := ballot3_prefers hn had.1 hcb.symm hca.symm
  have hb2 := ballot3_prefers hn had.1.symm hca.symm hcb.symm
  have hb3 := ballot3_prefers hn hcb.symm hca had.1.symm
  let P' : Profile N n := fun v => if v ∈ G then ballot3 hn had.1 hcb.symm hca.symm
    else if ballotPrefers (P v) a c then ballot3 hn had.1.symm hca.symm hcb.symm
    else ballot3 hn hcb.symm hca had.1.symm
  have h1 : strictOfWeak (F P') a b := had.2 P'
    (fun v hv => by dsimp only [P']; rw [ite_true_eq hv]; exact hb1.1)
    (fun v hv => by
      dsimp only [P']; rw [ite_false_eq hv]; split_ifs <;> [exact hb2.1; exact hb3.2.2])
  have h2 : strictOfWeak (F P') b c := hwp P' b c (fun v => by
    dsimp only [P']; split_ifs <;> [exact hb1.2.1; exact hb2.2.2; exact hb3.1])
  refine strictOfWeak_of_iia hiia (fun v => ?_) ((hwo P').strict_trans h1 h2)
  by_cases hv : v ∈ G
  · refine iff_of_true ?_ (hP v hv); dsimp only [P']; rw [ite_true_eq hv]; exact hb1.2.2
  · by_cases hvac : ballotPrefers (P v) a c
    · refine iff_of_true ?_ hvac
      dsimp only [P']; rw [ite_false_eq hv, ite_true_eq hvac]; exact hb2.2.1
    · refine iff_of_false (ballotPrefers_asymm ?_) hvac
      dsimp only [P']; rw [ite_false_eq hv, ite_false_eq hvac]; exact hb3.2.1

private theorem almostDecisive_to_decisive_left {N n : ℕ} (hn : 3 ≤ n)
    {F : Profile N n → Fin n → Fin n → Prop}
    (hwo : ∀ P, IsWeakOrder (F P)) (hwp : SatisfiesWeakPareto F) (hiia : SatisfiesIIA F)
    {G : Finset (Fin N)} {a b c : Fin n} (had : AlmostDecisive F G a b)
    (hca : c ≠ a) (hcb : c ≠ b) : Decisive F G c b := by
  classical
  refine ⟨hcb, fun P hP => ?_⟩
  have hb1 := ballot3_prefers hn hca had.1 hcb
  have hb2 := ballot3_prefers hn hcb had.1.symm hca
  have hb3 := ballot3_prefers hn hcb.symm hca had.1.symm
  let P' : Profile N n := fun v => if v ∈ G then ballot3 hn hca had.1 hcb
    else if ballotPrefers (P v) c b then ballot3 hn hcb had.1.symm hca
    else ballot3 hn hcb.symm hca had.1.symm
  have h1 : strictOfWeak (F P') c a := hwp P' c a (fun v => by
    dsimp only [P']; split_ifs <;> [exact hb1.1; exact hb2.2.2; exact hb3.2.1])
  have h2 : strictOfWeak (F P') a b := had.2 P'
    (fun v hv => by dsimp only [P']; rw [ite_true_eq hv]; exact hb1.2.1)
    (fun v hv => by
      dsimp only [P']; rw [ite_false_eq hv]; split_ifs <;> [exact hb2.2.1; exact hb3.2.2])
  refine strictOfWeak_of_iia hiia (fun v => ?_) ((hwo P').strict_trans h1 h2)
  by_cases hv : v ∈ G
  · refine iff_of_true ?_ (hP v hv); dsimp only [P']; rw [ite_true_eq hv]; exact hb1.2.2
  · by_cases hvcb : ballotPrefers (P v) c b
    · refine iff_of_true ?_ hvcb
      dsimp only [P']; rw [ite_false_eq hv, ite_true_eq hvcb]; exact hb2.1
    · refine iff_of_false (ballotPrefers_asymm ?_) hvcb
      dsimp only [P']; rw [ite_false_eq hv, ite_false_eq hvcb]; exact hb3.1

private theorem decisive_to_almost {N n : ℕ} {F : Profile N n → Fin n → Fin n → Prop}
    {G : Finset (Fin N)} {a b : Fin n} (hd : Decisive F G a b) : AlmostDecisive F G a b :=
  ⟨hd.1, fun P hG _ => hd.2 P hG⟩

private theorem field_expansion {N n : ℕ} (hn : 3 ≤ n)
    {F : Profile N n → Fin n → Fin n → Prop}
    (hwo : ∀ P, IsWeakOrder (F P)) (hwp : SatisfiesWeakPareto F) (hiia : SatisfiesIIA F)
    {G : Finset (Fin N)} {a b : Fin n} (had : AlmostDecisive F G a b) :
    ∀ x y : Fin n, x ≠ y → Decisive F G x y := by
  obtain ⟨c, hca, hcb⟩ := exists_third_cand hn (a := a) (b := b)
  have dac := almostDecisive_to_decisive_right hn hwo hwp hiia had hca hcb
  have dbc := almostDecisive_to_decisive_left hn hwo hwp hiia (decisive_to_almost dac)
    had.1.symm hcb.symm
  have dba := almostDecisive_to_decisive_right hn hwo hwp hiia (decisive_to_almost dbc)
    had.1 hca.symm
  have dab := almostDecisive_to_decisive_right hn hwo hwp hiia (decisive_to_almost dac)
    had.1.symm hcb.symm
  have aba := decisive_to_almost dba
  intro x y hxy
  by_cases hxa : x = a
  · subst hxa; by_cases hyb : y = b
    · exact hyb ▸ dab
    · exact almostDecisive_to_decisive_right hn hwo hwp hiia had hxy.symm hyb
  · by_cases hxb : x = b
    · subst hxb; by_cases hya : y = a
      · exact hya ▸ dba
      · exact almostDecisive_to_decisive_right hn hwo hwp hiia aba hxy.symm hya
    · by_cases hyb : y = b
      · exact hyb ▸ almostDecisive_to_decisive_left hn hwo hwp hiia had hxa hxb
      · by_cases hya : y = a
        · exact hya ▸ almostDecisive_to_decisive_left hn hwo hwp hiia aba hxb hxa
        · exact almostDecisive_to_decisive_left hn hwo hwp hiia
            (decisive_to_almost (almostDecisive_to_decisive_right hn hwo hwp hiia had hya hyb))
            hxa hxy

private theorem decisive_nonempty {N n : ℕ} (hn : 3 ≤ n)
    {F : Profile N n → Fin n → Fin n → Prop} (hwp : SatisfiesWeakPareto F)
    {G : Finset (Fin N)} (hdec : ∀ x y : Fin n, x ≠ y → Decisive F G x y) : G.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩; let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  let P : Profile N n := fun _ => ballot3 hn hbc hac.symm hab.symm
  exact (hwp P b a (fun _ => (ballot3_prefers hn hbc hac.symm hab.symm).2.2)).2
    ((hdec a b hab).2 P (fun _ hv => by simp at hv)).1

private theorem contraction_lemma {N n : ℕ} (hn : 3 ≤ n)
    {F : Profile N n → Fin n → Fin n → Prop}
    (hwo : ∀ P, IsWeakOrder (F P)) (hwp : SatisfiesWeakPareto F) (hiia : SatisfiesIIA F)
    {G : Finset (Fin N)} (hcard : 2 ≤ G.card)
    (hdec : ∀ x y : Fin n, x ≠ y → Decisive F G x y) :
    ∃ G' : Finset (Fin N), G'.Nonempty ∧ G'.card < G.card ∧
      ∀ x y : Fin n, x ≠ y → Decisive F G' x y := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
  let G₁ : Finset (Fin N) := {v₀}; let G₂ : Finset (Fin N) := G.erase v₀
  have hG₂_card : G₂.card = G.card - 1 := Finset.card_erase_of_mem hv₀
  have hG₂_ne : G₂.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩; let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hb1 := ballot3_prefers hn hab hbc hac
  have hb2 := ballot3_prefers hn hbc hac.symm hab.symm
  have hb3 := ballot3_prefers hn hac.symm hab hbc.symm
  let P : Profile N n := fun v => if v ∈ G₁ then ballot3 hn hab hbc hac
    else if v ∈ G₂ then ballot3 hn hbc hac.symm hab.symm else ballot3 hn hac.symm hab hbc.symm
  have hbc_soc : strictOfWeak (F P) b c := (hdec b c hbc).2 P fun v hv => by
    dsimp only [P]; by_cases hv1 : v ∈ G₁
    · rw [ite_true_eq hv1]; exact hb1.2.1
    · have hv2 : v ∈ G₂ := Finset.mem_erase.mpr ⟨fun heq => hv1 (by simp [G₁, heq]), hv⟩
      rw [ite_false_eq hv1, ite_true_eq hv2]; exact hb2.1
  by_cases hac_soc : strictOfWeak (F P) a c
  · refine ⟨G₁, Finset.singleton_nonempty v₀, by simp [G₁]; omega,
      field_expansion hn hwo hwp hiia ⟨hac, fun P' hP'1 hP'2 =>
        strictOfWeak_of_iia hiia (fun v => by
          by_cases hv1 : v ∈ G₁
          · refine iff_of_true ?_ (hP'1 v hv1); dsimp only [P]; rw [ite_true_eq hv1]; exact hb1.2.2
          · refine iff_of_false (ballotPrefers_asymm ?_) (ballotPrefers_asymm (hP'2 v hv1))
            dsimp only [P]; rw [ite_false_eq hv1]; split_ifs <;> [exact hb2.2.1; exact hb3.1])
          hac_soc⟩⟩
  · have hba_soc := (hwo P).strict_of_strict_of_weak hbc_soc
      (((hwo P).not_strictOfWeak_iff a c).mp hac_soc)
    refine ⟨G₂, hG₂_ne, by omega, field_expansion hn hwo hwp hiia ⟨hab.symm, fun P' hP'1 hP'2 =>
      strictOfWeak_of_iia hiia (fun v => by
        by_cases hv2 : v ∈ G₂
        · have hv1 : v ∉ G₁ := fun h => (Finset.mem_erase.mp hv2).1 (Finset.mem_singleton.mp h)
          refine iff_of_true ?_ (hP'1 v hv2)
          dsimp only [P]; rw [ite_false_eq hv1, ite_true_eq hv2]; exact hb2.2.2
        · refine iff_of_false (ballotPrefers_asymm ?_) (ballotPrefers_asymm (hP'2 v hv2))
          dsimp only [P]; split_ifs <;> [exact hb1.1; exact hb3.2.1]) hba_soc⟩⟩

/-- Arrow's Impossibility Theorem: for `3 ≤ n` candidates and `1 ≤ N` voters, every social welfare
function mapping all preference profiles to weak orders and satisfying Weak Pareto and IIA has a
dictator. -/
theorem arrow_impossibility {N n : ℕ} (hn : 3 ≤ n) (_hN : 1 ≤ N)
    (F : Profile N n → Fin n → Fin n → Prop)
    (hwo : ∀ P, IsWeakOrder (F P)) (hwp : SatisfiesWeakPareto F) (hiia : SatisfiesIIA F) :
    ∃ d : Fin N, IsDictator F d := by
  have huniv : ∀ x y : Fin n, x ≠ y → Decisive F Finset.univ x y :=
    fun x y hxy => ⟨hxy, fun P hP => hwp P x y (fun v => hP v (Finset.mem_univ v))⟩
  suffices ∀ (k : ℕ) (G : Finset (Fin N)), G.card = k →
      (∀ x y : Fin n, x ≠ y → Decisive F G x y) → ∃ d : Fin N, IsDictator F d from
    this Finset.univ.card Finset.univ rfl huniv
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hGk hGdec; have hGne : G.Nonempty := decisive_nonempty hn hwp hGdec
    by_cases h1 : G.card = 1
    · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨d, fun P i j hij => (hGdec i j (ballotPrefers_ne hij)).2 P (fun v hv => by
        rw [Finset.mem_singleton.mp hv]; exact hij)⟩
    · have h2 : 2 ≤ G.card := by have := Finset.card_pos.mpr hGne; omega
      obtain ⟨G', _, hlt, hG'dec⟩ := contraction_lemma hn hwo hwp hiia h2 hGdec
      exact ih G'.card (hGk ▸ hlt) G' rfl hG'dec

/-! ### 4. Positive Arrow Theorem on Strongly Transitive Profiles $\mathbb{ST}_A^n$ -/

/-- Weak social preference induced by pairwise majority comparison: $0 \le d_{i, j}$. -/
def pairWeakOrder {N n : ℕ} (P : Profile N n) (i j : Fin n) : Prop :=
  0 ≤ asymEntry (profilePairVec P) i j

theorem pairWeakOrder_def {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    pairWeakOrder P i j ↔ 0 ≤ asymEntry (profilePairVec P) i j := Iff.rfl

/-- Strict pairwise majority preference holds iff $0 < d_{i, j}$. -/
theorem strictOfWeak_pairWeakOrder_iff {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    strictOfWeak (pairWeakOrder P) i j ↔ 0 < asymEntry (profilePairVec P) i j := by
  rw [strictOfWeak_def, pairWeakOrder_def, pairWeakOrder_def, asymEntry_swap]
  exact ⟨fun ⟨_, hnot⟩ => by linarith, fun hpos => ⟨le_of_lt hpos, by linarith⟩⟩

/-- Weak social preference induced by the Borda Count: `bordaScore P j ≤ bordaScore P i`. -/
def bordaWeakOrder {N n : ℕ} (P : Profile N n) (i j : Fin n) : Prop :=
  bordaScore P j ≤ bordaScore P i

theorem bordaWeakOrder_def {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    bordaWeakOrder P i j ↔ bordaScore P j ≤ bordaScore P i := Iff.rfl

/-- Strict Borda preference holds iff `bordaScore P j < bordaScore P i`. -/
theorem strictOfWeak_bordaWeakOrder_iff {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    strictOfWeak (bordaWeakOrder P) i j ↔ bordaScore P j < bordaScore P i := by
  rw [strictOfWeak_def, bordaWeakOrder_def, bordaWeakOrder_def]
  exact ⟨fun ⟨_, hnot⟩ => lt_of_not_ge hnot, fun hlt => ⟨le_of_lt hlt, not_le_of_gt hlt⟩⟩

/-- The Borda Count always produces a weak order. -/
theorem isWeakOrder_bordaWeakOrder {N n : ℕ} (P : Profile N n) : IsWeakOrder (bordaWeakOrder P) :=
  ⟨fun i j => le_total (bordaScore P j) (bordaScore P i),
    fun _ _ _ hij hjk => le_trans hjk hij⟩

/-- Pairwise majority produces a weak order on strongly transitive profiles. -/
theorem isWeakOrder_pairWeakOrder_of_mem {N n : ℕ} {P : Profile N n}
    (hP : profilePairVec P ∈ stronglyTransitiveSubspace n) : IsWeakOrder (pairWeakOrder P) := by
  refine ⟨fun i j => ?_, fun i j k hij hjk => ?_⟩
  · rcases le_total 0 (asymEntry (profilePairVec P) i j) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [pairWeakOrder_def, asymEntry_swap]; linarith)
  · rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_def] at hP
    rw [pairWeakOrder_def] at hij hjk ⊢; linarith [hP i j k]

/-- On strongly transitive profiles, Borda and pairwise majority weak orders coincide. -/
theorem bordaWeakOrder_eq_pairWeakOrder_of_mem {N n : ℕ} {P : Profile N n}
    (hP : profilePairVec P ∈ stronglyTransitiveSubspace n) :
    bordaWeakOrder P = pairWeakOrder P := by
  ext i j; have hsub := bordaScore_sub_eq_mul_stProj P i j
  rw [stProj_eq_self_iff.mpr hP] at hsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  rw [bordaWeakOrder_def, pairWeakOrder_def]
  exact ⟨fun hle => nonneg_of_mul_nonneg_right (by linarith) hn_pos,
    fun hnn => by have := mul_nonneg (le_of_lt hn_pos) hnn; linarith⟩

/-- Pairwise majority unconditionally satisfies Weak Pareto for `1 ≤ N`. -/
theorem pairWeakOrder_satisfiesWeakPareto {N n : ℕ} (hN : 1 ≤ N) :
    SatisfiesWeakPareto (pairWeakOrder (N := N) (n := n)) := by
  intro P i j huniv
  rw [strictOfWeak_pairWeakOrder_iff,
    asymEntry_profilePairVec_of_ne P (ballotPrefers_ne (huniv ⟨0, hN⟩))]
  have htally : pairTally P i j = N := by
    rw [pairTally_def, Finset.filter_true_of_mem (fun v _ => huniv v), Finset.card_univ,
      Fintype.card_fin]
  rw [htally]; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; linarith

/-- Pairwise majority satisfies Weak Pareto on strongly transitive profiles for `1 ≤ N`. -/
theorem pairWeakOrder_satisfiesWeakParetoOn_st {N n : ℕ} (hN : 1 ≤ N) :
    SatisfiesWeakParetoOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      pairWeakOrder := fun P _ => pairWeakOrder_satisfiesWeakPareto hN P

/-- The Borda Count unconditionally satisfies Weak Pareto for `1 ≤ N`. -/
theorem bordaWeakOrder_satisfiesWeakPareto {N n : ℕ} (hN : 1 ≤ N) :
    SatisfiesWeakPareto (bordaWeakOrder (N := N) (n := n)) := by
  intro P i j huniv
  have hpt : ∀ w : Fin N, ((n - 1 - (ballotRank (P w) j : ℕ) : ℕ) : ℝ) <
      ((n - 1 - (ballotRank (P w) i : ℕ) : ℕ) : ℝ) := fun w => by
    have hlt := (ballotPrefers_def (P w) i j).mp (huniv w)
    have hjb : (ballotRank (P w) j : ℕ) ≤ n - 1 := by have := (ballotRank (P w) j).2; omega
    exact Nat.cast_lt.mpr (by omega)
  rw [strictOfWeak_bordaWeakOrder_iff, bordaScore_def, bordaScore_def]
  exact Finset.sum_lt_sum (fun v _ => le_of_lt (hpt v)) ⟨⟨0, hN⟩, Finset.mem_univ _, hpt ⟨0, hN⟩⟩

/-- The Borda Count satisfies Weak Pareto on strongly transitive profiles for `1 ≤ N`. -/
theorem bordaWeakOrder_satisfiesWeakParetoOn_st {N n : ℕ} (hN : 1 ≤ N) :
    SatisfiesWeakParetoOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      bordaWeakOrder := fun P _ => bordaWeakOrder_satisfiesWeakPareto hN P

/-- Pairwise majority unconditionally satisfies IIA. -/
theorem pairWeakOrder_satisfiesIIA {N n : ℕ} : SatisfiesIIA (pairWeakOrder (N := N) (n := n)) := by
  intro P P' i j hagree
  by_cases hij : i = j
  · subst hij; simp [pairWeakOrder_def]
  · have htally : pairTally P i j = pairTally P' i j := by
      simp only [pairTally_def]
      exact congrArg Finset.card (Finset.filter_congr fun v _ => hagree v)
    have hentry : asymEntry (profilePairVec P) i j = asymEntry (profilePairVec P') i j := by
      rw [asymEntry_profilePairVec_of_ne P hij, asymEntry_profilePairVec_of_ne P' hij, htally]
    have hswap : asymEntry (profilePairVec P) j i = asymEntry (profilePairVec P') j i := by
      rw [asymEntry_swap (profilePairVec P), asymEntry_swap (profilePairVec P'), hentry]
    rw [pairWeakOrder_def, pairWeakOrder_def, pairWeakOrder_def, pairWeakOrder_def, hentry, hswap]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Pairwise majority satisfies IIA on strongly transitive profiles. -/
theorem pairWeakOrder_satisfiesIIAOn_st {N n : ℕ} :
    SatisfiesIIAOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      pairWeakOrder := fun P P' _ _ => pairWeakOrder_satisfiesIIA P P'

/-- The Borda Count satisfies IIA on strongly transitive profiles. -/
theorem bordaWeakOrder_satisfiesIIAOn_st {N n : ℕ} :
    SatisfiesIIAOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      bordaWeakOrder := fun P P' hP hP' i j hagree => by
  rw [bordaWeakOrder_eq_pairWeakOrder_of_mem hP, bordaWeakOrder_eq_pairWeakOrder_of_mem hP']
  exact pairWeakOrder_satisfiesIIAOn_st P P' hP hP' i j hagree

/-- When `N` is odd and `3 ≤ n`, no `N`-voter linear ballot profile has `profilePairVec P ∈
stronglyTransitiveSubspace n` because all off-diagonal entries are half-integers. -/
theorem not_exists_profilePairVec_mem_st_of_odd {N n : ℕ} (hodd : Odd N) (hn : 3 ≤ n) :
    ¬ ∃ P : Profile N n, profilePairVec P ∈ stronglyTransitiveSubspace n := by
  rintro ⟨P, hP⟩; rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_def] at hP
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  have hst := hP i0 i1 i2
  rw [asymEntry_profilePairVec_of_ne P (by simp [i0, i1, Fin.ext_iff]),
    asymEntry_profilePairVec_of_ne P (by simp [i1, i2, Fin.ext_iff]),
    asymEntry_profilePairVec_of_ne P (by simp [i0, i2, Fin.ext_iff])] at hst
  have hint : ((2 * pairTally P i0 i1 + 2 * pairTally P i1 i2 : ℕ) : ℝ) =
      ((2 * pairTally P i0 i2 + N : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * pairTally P i0 i1 + 2 * pairTally P i1 i2 = 2 * pairTally P i0 i2 + N := by
    exact_mod_cast hint
  rcases hodd with ⟨m, rfl⟩; omega

private theorem val_ballotRank_revPerm {n : ℕ} (i : Fin n) :
    (ballotRank (Fin.revPerm : Ballot n) i : ℕ) = n - 1 - (i : ℕ) := by
  rw [ballotRank_def, Fin.revPerm_symm]
  change (Fin.rev i : ℕ) = n - 1 - (i : ℕ); rw [Fin.val_rev]; have := i.2; omega

private theorem ballotPrefers_revPerm_iff {n : ℕ} (i j : Fin n) :
    ballotPrefers (Fin.revPerm : Ballot n) i j ↔ j < i := by
  rw [ballotPrefers_def, val_ballotRank_revPerm, val_ballotRank_revPerm]
  have := i.2; have := j.2; change _ ↔ (j : ℕ) < (i : ℕ); omega

private theorem pairTally_refl_add_revPerm {N n : ℕ} {S : Finset (Fin N)}
    (hcard : 2 * S.card = N) {i j : Fin n} (hij : i ≠ j) :
    let P : Profile N n := fun v => if v ∈ S then Equiv.refl (Fin n) else Fin.revPerm
    pairTally P i j = S.card := by
  intro P; rw [pairTally_eq_sum_ite]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsum : (∑ v : Fin N, if ballotPrefers (P v) i j then 1 else 0) =
        ∑ v : Fin N, if v ∈ S then 1 else 0 := Finset.sum_congr rfl fun v _ => by
      by_cases hv : v ∈ S
      · rw [ite_true_eq (by dsimp only [P]; rw [ite_true_eq hv, ballotPrefers_refl_iff]; exact hlt),
          ite_true_eq hv]
      · rw [ite_false_eq (by
          dsimp only [P]; rw [ite_false_eq hv, ballotPrefers_revPerm_iff]; exact lt_asymm hlt),
          ite_false_eq hv]
    rw [hsum, ← Finset.card_filter]; simp
  · have hsum : (∑ v : Fin N, if ballotPrefers (P v) i j then 1 else 0) =
        ∑ v : Fin N, if v ∉ S then 1 else 0 := Finset.sum_congr rfl fun v _ => by
      by_cases hv : v ∈ S
      · rw [ite_false_eq (by
          dsimp only [P]; rw [ite_true_eq hv, ballotPrefers_refl_iff]; exact lt_asymm hgt),
          ite_false_eq (not_not_intro hv)]
      · rw [ite_true_eq (by
          dsimp only [P]; rw [ite_false_eq hv, ballotPrefers_revPerm_iff]; exact hgt),
          ite_true_eq hv]
    rw [hsum, ← Finset.card_filter, Finset.filter_notMem_eq_sdiff,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]; omega

/-- Pairwise majority has no dictator on strongly transitive profiles whenever `2 ≤ N`, `2 ≤ n`,
and either `Even N` or `n = 2` (so the domain is nonempty). -/
theorem pairWeakOrder_not_isDictatorOn_st {N n : ℕ} (hN : 2 ≤ N) (heven : Even N ∨ n = 2)
    (hn : 2 ≤ n) (d : Fin N) :
    ¬ IsDictatorOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      pairWeakOrder d := by
  classical
  intro hdict
  rcases heven with ⟨k, rfl⟩ | rfl
  · have hsub : k - 1 ≤ (Finset.univ.erase d : Finset (Fin (k + k))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsub
    let S : Finset (Fin (k + k)) := insert d T
    have hScard : S.card = k := by
      rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl), hTcard]
      omega
    let P : Profile (k + k) n := fun v => if v ∈ S then Equiv.refl (Fin n) else Fin.revPerm
    have hP0 : profilePairVec P = 0 := by
      rw [ext_asymEntry]; intro i j; rw [asymEntry_zero]; by_cases hij : i = j
      · subst hij; simp
      · rw [asymEntry_profilePairVec_of_ne P hij,
          pairTally_refl_add_revPerm (S := S) (by omega) hij, hScard]; push_cast; ring
    have hPmem : profilePairVec P ∈ stronglyTransitiveSubspace n :=
      hP0 ▸ (stronglyTransitiveSubspace n).zero_mem
    have hpref : ballotPrefers (P d) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      dsimp only [P]; rw [ite_true_eq (Finset.mem_insert_self d T), ballotPrefers_refl_iff]
      change (0 : ℕ) < 1; omega
    have hsoc := hdict P hPmem ⟨0, by omega⟩ ⟨1, by omega⟩ hpref
    rw [strictOfWeak_pairWeakOrder_iff, hP0, asymEntry_zero] at hsoc; exact lt_irrefl _ hsoc
  · let P : Profile N 2 := fun v => if v = d then Equiv.refl (Fin 2) else Fin.revPerm
    have hPmem : profilePairVec P ∈ stronglyTransitiveSubspace 2 := by
      rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_def]
      intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    have hpref : ballotPrefers (P d) 0 1 := by
      dsimp only [P]; rw [ite_true_eq rfl, ballotPrefers_refl_iff]; decide
    have hsoc := hdict P hPmem 0 1 hpref
    rw [strictOfWeak_pairWeakOrder_iff, asymEntry_profilePairVec_of_ne P (by decide)] at hsoc
    have htally : pairTally P 0 1 = 1 := by
      rw [pairTally_eq_sum_ite]
      have hcongr : (∑ v : Fin N, if ballotPrefers (P v) 0 1 then 1 else 0) =
          ∑ v : Fin N, if v = d then 1 else 0 := Finset.sum_congr rfl fun v _ => by
        by_cases hv : v = d
        · subst hv; rw [ite_true_eq hpref, ite_true_eq rfl]
        · have hnot : ¬ ballotPrefers (P v) 0 1 := by
            dsimp only [P]; rw [ite_false_eq hv, ballotPrefers_revPerm_iff]; decide
          rw [ite_false_eq hnot, ite_false_eq hv]
      rw [hcongr, Finset.sum_ite_eq' Finset.univ d, ite_true_eq (Finset.mem_univ d)]
    rw [htally] at hsoc; have hNreal : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN); linarith

/-- The Borda Count has no dictator on strongly transitive profiles whenever `2 ≤ N`, `2 ≤ n`,
and either `Even N` or `n = 2`. -/
theorem bordaWeakOrder_not_isDictatorOn_st {N n : ℕ} (hN : 2 ≤ N) (heven : Even N ∨ n = 2)
    (hn : 2 ≤ n) (d : Fin N) :
    ¬ IsDictatorOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      bordaWeakOrder d := fun hdict =>
  pairWeakOrder_not_isDictatorOn_st hN heven hn d fun P hP i j hij => by
    rw [← bordaWeakOrder_eq_pairWeakOrder_of_mem hP]; exact hdict P hP i j hij

/-- Positive Arrow theorem on $\mathbb{ST}_A^n$ for pairwise majority. -/
theorem pairWeakOrder_satisfies_arrow_positive_on_st {N n : ℕ} (hN : 1 ≤ N) :
    let D : Profile N n → Prop := fun P => profilePairVec P ∈ stronglyTransitiveSubspace n
    (∀ P, D P → IsWeakOrder (pairWeakOrder P)) ∧ SatisfiesWeakParetoOn D pairWeakOrder ∧
      SatisfiesIIAOn D pairWeakOrder ∧
      (2 ≤ N → Even N ∨ n = 2 → 2 ≤ n → ∀ d : Fin N, ¬ IsDictatorOn D pairWeakOrder d) :=
  ⟨fun _ hP => isWeakOrder_pairWeakOrder_of_mem hP, pairWeakOrder_satisfiesWeakParetoOn_st hN,
    pairWeakOrder_satisfiesIIAOn_st,
    fun hN2 hev hn2 d => pairWeakOrder_not_isDictatorOn_st hN2 hev hn2 d⟩

/-- Positive Arrow theorem on $\mathbb{ST}_A^n$ for the Borda Count. -/
theorem bordaWeakOrder_satisfies_arrow_positive_on_st {N n : ℕ} (hN : 1 ≤ N) :
    let D : Profile N n → Prop := fun P => profilePairVec P ∈ stronglyTransitiveSubspace n
    (∀ P, D P → IsWeakOrder (bordaWeakOrder P)) ∧ SatisfiesWeakParetoOn D bordaWeakOrder ∧
      SatisfiesIIAOn D bordaWeakOrder ∧
      (2 ≤ N → Even N ∨ n = 2 → 2 ≤ n → ∀ d : Fin N, ¬ IsDictatorOn D bordaWeakOrder d) :=
  ⟨fun P _ => isWeakOrder_bordaWeakOrder P, bordaWeakOrder_satisfiesWeakParetoOn_st hN,
    bordaWeakOrder_satisfiesIIAOn_st,
    fun hN2 hev hn2 d => bordaWeakOrder_not_isDictatorOn_st hN2 hev hn2 d⟩

/-! ### 5. Section 4: Intensity of IIA (IIIA) and Unrestricted Positive Arrow Theorem -/

/-- Individual IIIA rank-intensity vector of ballot `σ` with `(i, j)` entry
`rank σ j - rank σ i`. -/
def iiiaBallotVec {n : ℕ} (σ : Ballot n) : AsymPairSpace n :=
  ofSkewFun (fun i j => (ballotRank σ j : ℝ) - (ballotRank σ i : ℝ)) (fun i j => by ring)

theorem iiiaBallotVec_def {n : ℕ} (σ : Ballot n) : iiiaBallotVec σ =
    ofSkewFun (fun i j => (ballotRank σ j : ℝ) - (ballotRank σ i : ℝ))
      (fun i j => by ring) := by rfl

@[simp, grind =]
theorem asymEntry_iiiaBallotVec {n : ℕ} (σ : Ballot n) (i j : Fin n) :
    asymEntry (iiiaBallotVec σ) i j = (ballotRank σ j : ℝ) - (ballotRank σ i : ℝ) :=
  asymEntry_ofSkewFun _ _ i j

/-- Every individual IIIA ballot vector lies in $\mathbb{ST}_A^n$. -/
theorem iiiaBallotVec_mem_stronglyTransitiveSubspace {n : ℕ} (σ : Ballot n) :
    iiiaBallotVec σ ∈ stronglyTransitiveSubspace n := by
  rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
  exact ⟨fun i => -((ballotRank σ i : ℝ)), fun i j => by rw [asymEntry_iiiaBallotVec]; ring⟩

/-- Aggregate IIIA tally vector $\sum_v \mathbf{d}_{\mathrm{IIIA}}(P_v) \in \mathbb{ST}_A^n$. -/
def iiiaProfileVec {N n : ℕ} (P : Profile N n) : AsymPairSpace n := ∑ v : Fin N, iiiaBallotVec (P v)

theorem iiiaProfileVec_def {N n : ℕ} (P : Profile N n) :
    iiiaProfileVec P = ∑ v : Fin N, iiiaBallotVec (P v) := by rfl

@[simp, grind =]
theorem asymEntry_iiiaProfileVec {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    asymEntry (iiiaProfileVec P) i j =
      ∑ v : Fin N, ((ballotRank (P v) j : ℝ) - (ballotRank (P v) i : ℝ)) := by
  simp [iiiaProfileVec_def]

/-- Every aggregate IIIA profile vector lies in $\mathbb{ST}_A^n$. -/
theorem iiiaProfileVec_mem_stronglyTransitiveSubspace {N n : ℕ} (P : Profile N n) :
    iiiaProfileVec P ∈ stronglyTransitiveSubspace n :=
  Submodule.sum_mem _ fun v _ => iiiaBallotVec_mem_stronglyTransitiveSubspace (P v)

/-- The `(i, j)` entry of `iiiaProfileVec P` equals $\mathcal{B}(A_i) - \mathcal{B}(A_j)$. -/
theorem asymEntry_iiiaProfileVec_eq_bordaScore_sub {N n : ℕ} (P : Profile N n) (i j : Fin n) :
    asymEntry (iiiaProfileVec P) i j = bordaScore P i - bordaScore P j := by
  rw [asymEntry_iiiaProfileVec, bordaScore_def, bordaScore_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hi : (ballotRank (P v) i : ℕ) ≤ n - 1 := by have := (ballotRank (P v) i).2; omega
  have hj : (ballotRank (P v) j : ℕ) ≤ n - 1 := by have := (ballotRank (P v) j).2; omega
  rw [Nat.cast_sub hi, Nat.cast_sub hj]; ring

/-- The IIIA profile vector equals $n \cdot \mathbf{d}^n_{A, \mathrm{st}}(P)$. -/
theorem iiiaProfileVec_eq_nsmul_stProj {N n : ℕ} (P : Profile N n) :
    iiiaProfileVec P = (n : ℝ) • stProj n (profilePairVec P) := by
  rw [ext_asymEntry]; intro i j
  rw [asymEntry_smul, asymEntry_iiiaProfileVec_eq_bordaScore_sub, bordaScore_sub_eq_mul_stProj]

/-- Concrete IIIA values on `introProfile70`: $(1, 5, 4)$ confirming
$25 \cdot 2 + 23 \cdot (-1) + 22 \cdot (-1) = 5$ and strong transitivity $1 + 4 = 5$. -/
theorem asymEntry_iiiaProfileVec_introProfile70_values :
    asymEntry (iiiaProfileVec introProfile70) 0 1 = 1 ∧
      asymEntry (iiiaProfileVec introProfile70) 0 2 = 5 ∧
      asymEntry (iiiaProfileVec introProfile70) 1 2 = 4 := by
  obtain ⟨h0, h1, h2⟩ := bordaScore_introProfile70
  simp only [asymEntry_iiiaProfileVec_eq_bordaScore_sub, h0, h1, h2]; norm_num

/-- Intensity of IIA (IIIA): if every voter assigns the same rank-difference intensity
`rank (P v) j - rank (P v) i` in `P` and `P'`, social comparisons between `i` and `j` agree. -/
def SatisfiesIIIA {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) : Prop :=
  ∀ P P' : Profile N n, ∀ i j : Fin n,
    (∀ v : Fin N, (ballotRank (P v) j : ℝ) - (ballotRank (P v) i : ℝ) =
      (ballotRank (P' v) j : ℝ) - (ballotRank (P' v) i : ℝ)) →
      (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i)

theorem satisfiesIIIA_def {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) : SatisfiesIIIA F ↔
    ∀ P P' i j, (∀ v, (ballotRank (P v) j : ℝ) - (ballotRank (P v) i : ℝ) =
      (ballotRank (P' v) j : ℝ) - (ballotRank (P' v) i : ℝ)) →
        (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := Iff.rfl

theorem satisfiesIIIA_iff_asymEntry {N n : ℕ} (F : Profile N n → Fin n → Fin n → Prop) :
    SatisfiesIIIA F ↔ ∀ P P' i j, (∀ v, asymEntry (iiiaBallotVec (P v)) i j =
      asymEntry (iiiaBallotVec (P' v)) i j) → (F P i j ↔ F P' i j) ∧ (F P j i ↔ F P' j i) := by
  simp only [SatisfiesIIIA, asymEntry_iiiaBallotVec]

/-- The Borda Count unconditionally satisfies Intensity of IIA (IIIA) on all profiles. -/
theorem bordaWeakOrder_satisfiesIIIA {N n : ℕ} :
    SatisfiesIIIA (bordaWeakOrder (N := N) (n := n)) := by
  intro P P' i j hagree
  have hsum : asymEntry (iiiaProfileVec P) i j = asymEntry (iiiaProfileVec P') i j := by
    rw [asymEntry_iiiaProfileVec, asymEntry_iiiaProfileVec]
    exact Finset.sum_congr rfl fun v _ => hagree v
  rw [asymEntry_iiiaProfileVec_eq_bordaScore_sub,
    asymEntry_iiiaProfileVec_eq_bordaScore_sub] at hsum
  rw [bordaWeakOrder_def, bordaWeakOrder_def, bordaWeakOrder_def, bordaWeakOrder_def]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- For `2 ≤ N` voters and `2 ≤ n` candidates, no voter is a Borda dictator on the unrestricted
profile domain. -/
theorem bordaWeakOrder_not_isDictator {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) (d : Fin N) :
    ¬ IsDictator (bordaWeakOrder (N := N) (n := n)) d := by
  intro hdict
  let P : Profile N n := fun v => if v = d then Equiv.refl (Fin n) else Fin.revPerm
  have hpref : ballotPrefers (P d) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    dsimp only [P]; rw [ite_true_eq rfl, ballotPrefers_refl_iff]; change (0 : ℕ) < 1; omega
  have hsoc := hdict P ⟨0, by omega⟩ ⟨1, by omega⟩ hpref
  rw [strictOfWeak_bordaWeakOrder_iff, bordaScore_def, bordaScore_def] at hsoc
  have heval : ∀ i : Fin n,
      (∑ v : Fin N, ((n - 1 - (ballotRank (P v) i : ℕ) : ℕ) : ℝ)) =
        ((n - 1 - (i : ℕ) : ℕ) : ℝ) + ((N : ℝ) - 1) * (i : ℝ) := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hd : ((n - 1 - (ballotRank (P d) i : ℕ) : ℕ) : ℝ) = ((n - 1 - (i : ℕ) : ℕ) : ℝ) := by
      simp [P]
    have hrest : (∑ v ∈ Finset.univ.erase d,
        ((n - 1 - (ballotRank (P v) i : ℕ) : ℕ) : ℝ)) = ((N : ℝ) - 1) * (i : ℝ) := by
      have hterm : ∀ v ∈ Finset.univ.erase d,
          ((n - 1 - (ballotRank (P v) i : ℕ) : ℕ) : ℝ) = (i : ℝ) := fun v hv => by
        have hne : v ≠ d := (Finset.mem_erase.mp hv).1
        have hr : (ballotRank (P v) i : ℕ) = n - 1 - (i : ℕ) := by
          dsimp only [P]; rw [ite_false_eq hne, val_ballotRank_revPerm]
        have hi := i.2
        have hsub : n - 1 - (n - 1 - (i : ℕ)) = (i : ℕ) := by omega
        rw [hr, hsub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hd, hrest]
  rw [heval ⟨0, by omega⟩, heval ⟨1, by omega⟩] at hsoc; push_cast at hsoc
  have h1 : ((n - 1 - 0 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    have hs : n - 1 - 1 = n - 2 := by omega
    rw [hs, Nat.cast_sub hn]; norm_num
  rw [h1, h2] at hsoc; have hNreal : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN); linarith

/-- Positive Arrow theorem under IIIA: on the unrestricted domain of all `N`-voter `n`-candidate
profiles, the Borda Count satisfies weak order, Weak Pareto (`1 ≤ N`), IIIA, and non-dictatorship
(`2 ≤ N`, `2 ≤ n`). -/
theorem bordaWeakOrder_satisfies_iiia_arrow_positive {N n : ℕ} (hN : 1 ≤ N) :
    (∀ P : Profile N n, IsWeakOrder (bordaWeakOrder P)) ∧
      SatisfiesWeakPareto (bordaWeakOrder (N := N) (n := n)) ∧
      SatisfiesIIIA (bordaWeakOrder (N := N) (n := n)) ∧
      (2 ≤ N → 2 ≤ n → ∀ d : Fin N, ¬ IsDictator (bordaWeakOrder (N := N) (n := n)) d) :=
  ⟨fun P => isWeakOrder_bordaWeakOrder P, bordaWeakOrder_satisfiesWeakPareto hN,
    bordaWeakOrder_satisfiesIIIA, fun hN2 hn2 d => bordaWeakOrder_not_isDictator hN2 hn2 d⟩

end Papers.arxiv_2204_13230
