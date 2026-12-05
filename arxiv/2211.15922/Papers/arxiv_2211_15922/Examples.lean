module

/- Source paper attribution (adapted work):
   Adapted from: Huarong Zhang and Dongsheng Zhao, "The Sheaf Representation of Residuated
   Lattices", arXiv:2211.15922 (v2), https://arxiv.org/abs/2211.15922 (ENTICS Vol. 2, 2023,
   entics:10399, https://doi.org/10.46298/entics.10399). Copyright (c) 2022-2023 H. Zhang,
   D. Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source paper;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2211_15922.PrimeSpectrum

/-!
# Concrete Residuated Lattice Examples, Filter Classifications, and Germ Filters

This module formalizes the finite residuated lattice examples of Zhang and Zhao together with an
explicit non-idempotent, non-linearly ordered product residuated lattice benchmark:

1. `Papers.arxiv_2211_15922.FiveElemDiamondTop`: the five-element residuated lattice
   `{0, a, b, c, 1}` with `0 < a, b < c < 1` and `a, b` incomparable, complete classification of
   its five filters `{1}`, `{c, 1}`, `{a, c, 1}`, `{b, c, 1}`, `L` and three prime filters `{1}`,
   `{a, c, 1}`, `{b, c, 1}`, and calculation of their stalk germ filters `O(P) = {1}`.
2. `Papers.arxiv_2211_15922.FourElemDiamond`: the four-element diamond residuated lattice
   `{0, a, b, 1}` with `0 < a, b < 1` and `a, b` incomparable, its residuated-lattice isomorphism
   with the Boolean product `Bool × Bool`, complete classification of its four filters and two prime
   filters `{a, 1}`, `{b, 1}`, and calculation of their germ filters `O({a, 1}) = {a, 1}` and
   `O({b, 1}) = {b, 1}`.
3. `Papers.arxiv_2211_15922.ThreeElemLukasiewicz`: the three-element Łukasiewicz chain
   `{0, mid, 1}` with `mid * mid = 0 ≠ mid = mid ⊓ mid`, and its binary product
   `ThreeElemLukasiewicz × ThreeElemLukasiewicz`, witnessing a non-idempotent, non-linearly ordered
   bounded commutative residuated lattice with distinct prime filters whose germ filters strictly
   exceed `⊥`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_15922`:

- `FiveElemDiamondTop`, `FiveElemDiamondTop.filters_univ`, `FiveElemDiamondTop.filterOne_isPrime`,
  `FiveElemDiamondTop.primeSpectrum_ne_pair`, `FiveElemDiamondTop.primeSpectrum_eq_triple`,
  `FiveElemDiamondTop.germsFilter_primeA`, `FiveElemDiamondTop.germsFilter_primeB`,
  `FiveElemDiamondTop.germsFilter_primeOne`.
- `FourElemDiamond`, `FourElemDiamond.equivBoolProd`, `FourElemDiamond.filters_univ`,
  `FourElemDiamond.primeSpectrum_eq_pair`, `FourElemDiamond.germsFilter_primeA`,
  `FourElemDiamond.germsFilter_primeB`.
- `ThreeElemLukasiewicz`, `ThreeElemLukasiewicz.primeFst`, `ThreeElemLukasiewicz.primeSnd`,
  `ThreeElemLukasiewicz.prod_nonidempotent_nonlinear_two_primes`.

## Source correspondence

Corresponds to
`The_sheaf_representations_of_residuated_lattices.tex`:

- Example 2.16: `Papers.arxiv_2211_15922.FiveElemDiamondTop`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterOne`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterC`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterA`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterB`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filterAll`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.filters_univ`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.primeSpectrum_ne_pair`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.primeSpectrum_eq_triple`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.germsFilter_primeA`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.germsFilter_primeB`,
  `Papers.arxiv_2211_15922.FiveElemDiamondTop.germsFilter_primeOne`.
- Example 2.17: `Papers.arxiv_2211_15922.FourElemDiamond`,
  `Papers.arxiv_2211_15922.FourElemDiamond.equivBoolProd`,
  `Papers.arxiv_2211_15922.FourElemDiamond.filterOne`,
  `Papers.arxiv_2211_15922.FourElemDiamond.filterA`,
  `Papers.arxiv_2211_15922.FourElemDiamond.filterB`,
  `Papers.arxiv_2211_15922.FourElemDiamond.filterAll`,
  `Papers.arxiv_2211_15922.FourElemDiamond.filters_univ`,
  `Papers.arxiv_2211_15922.FourElemDiamond.primeSpectrum_eq_pair`,
  `Papers.arxiv_2211_15922.FourElemDiamond.germsFilter_primeA`,
  `Papers.arxiv_2211_15922.FourElemDiamond.germsFilter_primeB`.

## Formalization Notes

- Formalization note on Example 2.16: under Definition 2.8, a filter `P` is prime whenever `P` is
  proper and `x ⊔ y ∈ P` implies `x ∈ P` or `y ∈ P`. In the five-element lattice
  `L = {0, a, b, c, 1}` with `0 < a, b < c < 1`, the top element `1` is join-irreducible
  (`x ⊔ y = 1 ↔ x = 1 ∨ y = 1`), so the proper filter `{1}` (`FiveElemDiamondTop.filterOne`) is
  also a prime filter alongside `{a, c, 1}` (`FiveElemDiamondTop.filterA`) and `{b, c, 1}`
  (`FiveElemDiamondTop.filterB`), with `O({1}) = {1}` (`FiveElemDiamondTop.germsFilter_primeOne`).
  Example 2.16 lists only `{a, c, 1}` and `{b, c, 1}` as the prime filters of `L`; we record this
  statement discrepancy via `FiveElemDiamondTop.primeSpectrum_ne_pair` and
  `FiveElemDiamondTop.coe_filterA_inter_filterB` (`{a, c, 1} ∩ {b, c, 1} = {c, 1} ≠ {1}`, which
  would otherwise conflict with Proposition 3.16) and establish the three-element classification
  `Spec(L) = {{1}, {a, c, 1}, {b, c, 1}}` in `FiveElemDiamondTop.primeSpectrum_eq_triple`.
-/

@[expose] public section

namespace Papers.arxiv_2211_15922

open PaperLib
open BoundedCommResiduatedLattice

section Helpers
variable {L : Type*} [BoundedCommResiduatedLattice L]

private lemma mem_principal_iff_le_of_idempotent {e x : L} (he : e * e = e) :
    x ∈ ResiduatedFilter.principal e ↔ e ≤ x := by
  rw [ResiduatedFilter.mem_principal_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨1, by rwa [pow_one]⟩⟩
  have hpow : ∀ k : ℕ, k = 0 ∨ e ^ k = e := by
    intro k; induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      right; rcases ih with rfl | hk
      · simp
      · rw [pow_succ, hk, he]
  rcases hpow n with rfl | hen
  · rw [pow_zero] at hn; exact (le_one e).trans hn
  · rwa [hen] at hn

private lemma filter_ne_of_mem_notMem {F G : ResiduatedFilter L} {x : L}
    (hxF : x ∈ F) (hxG : x ∉ G) : F ≠ G := fun h ↦ hxG (h ▸ hxF)

private lemma primeSpectrum_ne_of_mem_notMem {P Q : PrimeSpectrum L} {x : L}
    (hxP : x ∈ P) (hxQ : x ∉ Q) : P ≠ Q := fun h ↦ hxQ (h ▸ hxP)

end Helpers

/-! ### Section 1: Five-Element Diamond-With-Top Residuated Lattice (`FiveElemDiamondTop`) -/

/-- The five-element lattice `{0, a, b, c, 1}` with `0 < a, b < c < 1` and `a`, `b` incomparable,
equipped with a residuated lattice structure. -/
inductive FiveElemDiamondTop
  /-- Least element `0`. -/ | zero
  /-- Left incomparable atom `a` above `0` and below `c`. -/ | a
  /-- Right incomparable atom `b` above `0` and below `c`. -/ | b
  /-- Coatom `c = a ⊔ b` strictly below `1`. -/ | c
  /-- Greatest element and multiplicative identity `1`. -/ | one
  deriving DecidableEq

namespace FiveElemDiamondTop

/-- Finite enumeration of the five elements of `FiveElemDiamondTop`. -/
instance instFintype : Fintype FiveElemDiamondTop where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

/-- `FiveElemDiamondTop` has exactly `5` elements. -/
@[simp] theorem card : Fintype.card FiveElemDiamondTop = 5 := rfl
/-- `FiveElemDiamondTop` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial FiveElemDiamondTop := ⟨⟨.zero, .one, by decide⟩⟩

/-- Boolean order comparison on `FiveElemDiamondTop` (`0 < a, b < c < 1` with `a, b`
incomparable). -/
def leBool : FiveElemDiamondTop → FiveElemDiamondTop → Bool
  | .zero, _ => true
  | .a, .a | .a, .c | .a, .one => true
  | .b, .b | .b, .c | .b, .one => true
  | .c, .c | .c, .one => true
  | .one, .one => true
  | _, _ => false

/-- Lattice structure on `FiveElemDiamondTop` with `zero < a, b < c < one` and `a`, `b`
incomparable (`a ⊓ b = zero`, `a ⊔ b = c`). -/
instance instLattice : Lattice FiveElemDiamondTop where
  le x y := leBool x y = true
  sup x y := match x, y with
    | .zero, y => y | x, .zero => x | .one, _ => .one | _, .one => .one
    | .c, _ => .c | _, .c => .c | .a, .a => .a | .b, .b => .b | .a, .b => .c | .b, .a => .c
  inf x y := match x, y with
    | .zero, _ => .zero | _, .zero => .zero | .one, y => y | x, .one => x
    | .c, y => y | x, .c => x | .a, .a => .a | .b, .b => .b
    | .a, .b => .zero | .b, .a => .zero
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable `≤` relation on `FiveElemDiamondTop`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : FiveElemDiamondTop → FiveElemDiamondTop → Prop)
  | x, y => inferInstanceAs (Decidable (leBool x y = true))
/-- Decidable `<` relation on `FiveElemDiamondTop`. -/
instance instDecidableLT : DecidableRel ((· < ·) : FiveElemDiamondTop → FiveElemDiamondTop → Prop)
  | x, y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
/-- Bounded order structure on `FiveElemDiamondTop` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder FiveElemDiamondTop where
  top := .one; bot := .zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- The least element `⊥` of `FiveElemDiamondTop` is `zero`. -/
theorem bot_eq : (⊥ : FiveElemDiamondTop) = .zero := rfl
/-- The greatest element `⊤` of `FiveElemDiamondTop` is `one`. -/
theorem top_eq : (⊤ : FiveElemDiamondTop) = .one := rfl
/-- Strict order `zero < a` in `FiveElemDiamondTop`. -/
theorem zero_lt_a : (.zero : FiveElemDiamondTop) < .a := by decide
/-- Strict order `a < c` in `FiveElemDiamondTop`. -/
theorem a_lt_c : (.a : FiveElemDiamondTop) < .c := by decide
/-- Strict order `c < one` in `FiveElemDiamondTop`. -/
theorem c_lt_one : (.c : FiveElemDiamondTop) < .one := by decide
/-- Strict order `zero < b` in `FiveElemDiamondTop`. -/
theorem zero_lt_b : (.zero : FiveElemDiamondTop) < .b := by decide
/-- Strict order `b < c` in `FiveElemDiamondTop`. -/
theorem b_lt_c : (.b : FiveElemDiamondTop) < .c := by decide
/-- Incomparability `¬ (a ≤ b)` in `FiveElemDiamondTop`. -/
theorem not_a_le_b : ¬ ((.a : FiveElemDiamondTop) ≤ .b) := by decide
/-- Incomparability `¬ (b ≤ a)` in `FiveElemDiamondTop`. -/
theorem not_b_le_a : ¬ ((.b : FiveElemDiamondTop) ≤ .a) := by decide
/-- Binary meet `a ⊓ b = zero` in `FiveElemDiamondTop`. -/
@[simp, grind =] theorem a_inf_b : (.a : FiveElemDiamondTop) ⊓ .b = .zero := rfl
/-- Binary join `a ⊔ b = c` in `FiveElemDiamondTop`. -/
@[simp, grind =] theorem a_sup_b : (.a : FiveElemDiamondTop) ⊔ .b = .c := rfl

/-- Commutative monoid structure on `FiveElemDiamondTop` with unit `one` and explicit `5 × 5`
monoidal multiplication table. -/
instance instCommMonoid : CommMonoid FiveElemDiamondTop where
  mul x y := match x, y with
    | .zero, _ => .zero
    | .a, .zero => .zero | .a, .a => .a | .a, .b => .zero | .a, .c => .a | .a, .one => .a
    | .b, .zero => .zero | .b, .a => .zero | .b, .b => .b | .b, .c => .b | .b, .one => .b
    | .c, .zero => .zero | .c, .a => .a | .c, .b => .b | .c, .c => .c | .c, .one => .c
    | .one, y => y
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- The multiplicative identity `1` of `FiveElemDiamondTop` is `one`. -/
theorem one_eq : (1 : FiveElemDiamondTop) = .one := rfl

/-- Residual implication `⇨` on `FiveElemDiamondTop` given by its explicit `5 × 5` implication
table. -/
instance instHImp : HImp FiveElemDiamondTop where
  himp x y := match x, y with
    | .zero, _ => .one
    | .a, .zero => .b | .a, .a => .one | .a, .b => .b | .a, .c => .one | .a, .one => .one
    | .b, .zero => .a | .b, .a => .a | .b, .b => .one | .b, .c => .one | .b, .one => .one
    | .c, .zero => .zero | .c, .a => .a | .c, .b => .b | .c, .c => .one | .c, .one => .one
    | .one, y => y

/-- Commutative residuated lattice structure on `FiveElemDiamondTop`. -/
instance instCommResiduatedLattice : CommResiduatedLattice FiveElemDiamondTop where
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Bounded commutative residuated lattice structure on `FiveElemDiamondTop`. -/
instance instBoundedCommResiduatedLattice : BoundedCommResiduatedLattice FiveElemDiamondTop where
  one_eq_top := rfl

/-- Join-irreducibility of `1` in `FiveElemDiamondTop`: `x ⊔ y = 1 ↔ x = 1 ∨ y = 1`. -/
theorem sup_eq_one_iff {x y : FiveElemDiamondTop} : x ⊔ y = 1 ↔ x = 1 ∨ y = 1 := by
  cases x <;> cases y <;> decide

/-- The least filter `{1}` on `FiveElemDiamondTop`. -/
def filterOne : ResiduatedFilter FiveElemDiamondTop := ⊥
/-- Definitional unfolding of `FiveElemDiamondTop.filterOne`. -/
theorem filterOne_def : filterOne = (⊥ : ResiduatedFilter FiveElemDiamondTop) := rfl
/-- The principal filter `{c, 1}` generated by `c` in `FiveElemDiamondTop`. -/
def filterC : ResiduatedFilter FiveElemDiamondTop := ResiduatedFilter.principal .c
/-- Definitional unfolding of `FiveElemDiamondTop.filterC`. -/
theorem filterC_def : filterC = ResiduatedFilter.principal (.c : FiveElemDiamondTop) := rfl
/-- The principal filter `{a, c, 1}` generated by `a` in `FiveElemDiamondTop`. -/
def filterA : ResiduatedFilter FiveElemDiamondTop := ResiduatedFilter.principal .a
/-- Definitional unfolding of `FiveElemDiamondTop.filterA`. -/
theorem filterA_def : filterA = ResiduatedFilter.principal (.a : FiveElemDiamondTop) := rfl
/-- The principal filter `{b, c, 1}` generated by `b` in `FiveElemDiamondTop`. -/
def filterB : ResiduatedFilter FiveElemDiamondTop := ResiduatedFilter.principal .b
/-- Definitional unfolding of `FiveElemDiamondTop.filterB`. -/
theorem filterB_def : filterB = ResiduatedFilter.principal (.b : FiveElemDiamondTop) := rfl
/-- The improper filter `⊤` consisting of all elements of `FiveElemDiamondTop`. -/
def filterAll : ResiduatedFilter FiveElemDiamondTop := ⊤
/-- Definitional unfolding of `FiveElemDiamondTop.filterAll`. -/
theorem filterAll_def : filterAll = (⊤ : ResiduatedFilter FiveElemDiamondTop) := rfl

@[simp, grind =] theorem mem_filterOne_iff {x : FiveElemDiamondTop} :
    x ∈ filterOne ↔ x = .one := Iff.rfl
@[simp, grind =] theorem mem_filterC_iff {x : FiveElemDiamondTop} :
    x ∈ filterC ↔ x = .c ∨ x = .one := by
  rw [filterC_def, mem_principal_iff_le_of_idempotent rfl]; cases x <;> decide
@[simp, grind =] theorem mem_filterA_iff {x : FiveElemDiamondTop} :
    x ∈ filterA ↔ x = .a ∨ x = .c ∨ x = .one := by
  rw [filterA_def, mem_principal_iff_le_of_idempotent rfl]; cases x <;> decide
@[simp, grind =] theorem mem_filterB_iff {x : FiveElemDiamondTop} :
    x ∈ filterB ↔ x = .b ∨ x = .c ∨ x = .one := by
  rw [filterB_def, mem_principal_iff_le_of_idempotent rfl]; cases x <;> decide
@[simp] theorem mem_filterAll (x : FiveElemDiamondTop) : x ∈ filterAll := trivial

/-- Underlying set of `filterOne` is `{one}`. -/
@[simp, grind =] theorem coe_filterOne : (filterOne : Set FiveElemDiamondTop) = {.one} := rfl
/-- Underlying set of `filterC` is `{c, one}`. -/
@[simp, grind =] theorem coe_filterC : (filterC : Set FiveElemDiamondTop) = {.c, .one} := by
  ext x; simp
/-- Underlying set of `filterA` is `{a, c, one}`. -/
@[simp, grind =] theorem coe_filterA : (filterA : Set FiveElemDiamondTop) = {.a, .c, .one} := by
  ext x; simp
/-- Underlying set of `filterB` is `{b, c, one}`. -/
@[simp, grind =] theorem coe_filterB : (filterB : Set FiveElemDiamondTop) = {.b, .c, .one} := by
  ext x; simp
/-- Underlying set of `filterAll` is `Set.univ`. -/
@[simp, grind =] theorem coe_filterAll : (filterAll : Set FiveElemDiamondTop) = Set.univ := rfl

/-- Every filter of `FiveElemDiamondTop` is one of `filterOne`, `filterC`, `filterA`, `filterB`, or
`filterAll`. -/
theorem eq_filterOne_or_filterC_or_filterA_or_filterB_or_filterAll
    (F : ResiduatedFilter FiveElemDiamondTop) :
    F = filterOne ∨ F = filterC ∨ F = filterA ∨ F = filterB ∨ F = filterAll := by
  have h1 : (.one : FiveElemDiamondTop) ∈ F := F.one_mem
  by_cases h0 : (.zero : FiveElemDiamondTop) ∈ F
  · exact Or.inr (Or.inr (Or.inr (Or.inr (ResiduatedFilter.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ F.mem_of_le h0 (by cases x <;> decide)⟩))))
  · by_cases ha : (.a : FiveElemDiamondTop) ∈ F
    · have hb : (.b : FiveElemDiamondTop) ∉ F := fun hb ↦ h0 (F.mul_mem ha hb)
      have hc : (.c : FiveElemDiamondTop) ∈ F := F.mem_of_le ha (by decide)
      exact Or.inr (Or.inr (Or.inl
        (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, hc, h1])))
    · by_cases hb : (.b : FiveElemDiamondTop) ∈ F
      · have hc : (.c : FiveElemDiamondTop) ∈ F := F.mem_of_le hb (by decide)
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, hc, h1]))))
      · by_cases hc : (.c : FiveElemDiamondTop) ∈ F
        · exact Or.inr (Or.inl
            (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, hc, h1]))
        · exact Or.inl
            (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, hc, h1])

/-- The complete set of filters of `FiveElemDiamondTop` is
`{filterOne, filterC, filterA, filterB, filterAll}`. -/
theorem filters_univ :
    (Set.univ : Set (ResiduatedFilter FiveElemDiamondTop)) =
      {filterOne, filterC, filterA, filterB, filterAll} := by
  ext F; simpa using eq_filterOne_or_filterC_or_filterA_or_filterB_or_filterAll F

/-- All five filters `filterOne`, `filterC`, `filterA`, `filterB`, `filterAll` of
`FiveElemDiamondTop` are pairwise distinct. -/
theorem nodup_filters :
    ([filterOne, filterC, filterA, filterB, filterAll] :
      List (ResiduatedFilter FiveElemDiamondTop)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨(filter_ne_of_mem_notMem (x := .c) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .a) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .b) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩,
    ⟨(filter_ne_of_mem_notMem (x := .a) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .b) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩,
    ⟨filter_ne_of_mem_notMem (x := .a) (by simp) (by simp),
      (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩,
    (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩

/-- The least filter `filterOne` (`{1}`) of `FiveElemDiamondTop` is prime because `1` is
join-irreducible (`x ⊔ y = 1 → x = 1 ∨ y = 1`). -/
theorem filterOne_isPrime : filterOne.IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq], fun {x y} hxy ↦ ?_⟩
  rw [mem_filterOne_iff] at hxy ⊢; rw [mem_filterOne_iff]
  revert hxy; cases x <;> cases y <;> decide

/-- The filter `filterA` (`{a, c, 1}`) of `FiveElemDiamondTop` is prime. -/
theorem filterA_isPrime : filterA.IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq], fun {x y} hxy ↦ ?_⟩
  rw [mem_filterA_iff] at hxy ⊢; rw [mem_filterA_iff]
  revert hxy; cases x <;> cases y <;> decide

/-- The filter `filterB` (`{b, c, 1}`) of `FiveElemDiamondTop` is prime. -/
theorem filterB_isPrime : filterB.IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq], fun {x y} hxy ↦ ?_⟩
  rw [mem_filterB_iff] at hxy ⊢; rw [mem_filterB_iff]
  revert hxy; cases x <;> cases y <;> decide

/-- The proper filter `filterC` (`{c, 1}`) of `FiveElemDiamondTop` is not prime since
`a ⊔ b = c ∈ filterC` while `a ∉ filterC` and `b ∉ filterC`. -/
theorem not_filterC_isPrime : ¬ filterC.IsPrime := fun h ↦ by
  have hab := h.mem_or_mem (show (.a : FiveElemDiamondTop) ⊔ .b ∈ filterC by simp)
  simp at hab

/-- The improper filter `filterAll` (`⊤`) of `FiveElemDiamondTop` is not prime. -/
theorem not_filterAll_isPrime : ¬ filterAll.IsPrime := by
  rw [filterAll_def]; exact ResiduatedFilter.not_isPrime_top

/-- Bundled point `{1}` of `PrimeSpectrum FiveElemDiamondTop`. -/
def primeOne : PrimeSpectrum FiveElemDiamondTop := ⟨filterOne, filterOne_isPrime⟩
/-- Definitional unfolding of `FiveElemDiamondTop.primeOne`. -/
theorem primeOne_def : primeOne = ⟨filterOne, filterOne_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeOne : primeOne.asFilter = filterOne := rfl
@[simp, grind =] theorem mem_primeOne_iff {x : FiveElemDiamondTop} :
    x ∈ primeOne ↔ x = .one := Iff.rfl
/-- Bundled point `{a, c, 1}` of `PrimeSpectrum FiveElemDiamondTop`. -/
def primeA : PrimeSpectrum FiveElemDiamondTop := ⟨filterA, filterA_isPrime⟩
/-- Definitional unfolding of `FiveElemDiamondTop.primeA`. -/
theorem primeA_def : primeA = ⟨filterA, filterA_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeA : primeA.asFilter = filterA := rfl
@[simp, grind =] theorem mem_primeA_iff {x : FiveElemDiamondTop} :
    x ∈ primeA ↔ x = .a ∨ x = .c ∨ x = .one := mem_filterA_iff
/-- Bundled point `{b, c, 1}` of `PrimeSpectrum FiveElemDiamondTop`. -/
def primeB : PrimeSpectrum FiveElemDiamondTop := ⟨filterB, filterB_isPrime⟩
/-- Definitional unfolding of `FiveElemDiamondTop.primeB`. -/
theorem primeB_def : primeB = ⟨filterB, filterB_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeB : primeB.asFilter = filterB := rfl
@[simp, grind =] theorem mem_primeB_iff {x : FiveElemDiamondTop} :
    x ∈ primeB ↔ x = .b ∨ x = .c ∨ x = .one := mem_filterB_iff
/-- `primeOne` and `primeA` are distinct points of `PrimeSpectrum FiveElemDiamondTop`. -/
theorem primeOne_ne_primeA : primeOne ≠ primeA :=
  (primeSpectrum_ne_of_mem_notMem (x := .a) (by simp) (by simp)).symm
/-- `primeOne` and `primeB` are distinct points of `PrimeSpectrum FiveElemDiamondTop`. -/
theorem primeOne_ne_primeB : primeOne ≠ primeB :=
  (primeSpectrum_ne_of_mem_notMem (x := .b) (by simp) (by simp)).symm
/-- `primeA` and `primeB` are distinct points of `PrimeSpectrum FiveElemDiamondTop`. -/
theorem primeA_ne_primeB : primeA ≠ primeB :=
  primeSpectrum_ne_of_mem_notMem (x := .a) (by simp) (by simp)
/-- All three prime filters `primeOne`, `primeA`, `primeB` of `FiveElemDiamondTop` are pairwise
distinct. -/
theorem nodup_primes :
    ([primeOne, primeA, primeB] : List (PrimeSpectrum FiveElemDiamondTop)).Nodup := by
  simp [primeOne_ne_primeA, primeOne_ne_primeB, primeA_ne_primeB]

/-- The intersection of `filterA` (`{a, c, 1}`) and `filterB` (`{b, c, 1}`) equals `{c, 1}`. -/
theorem coe_filterA_inter_filterB :
    (filterA : Set FiveElemDiamondTop) ∩ filterB = {.c, .one} := by
  ext x; cases x <;> simp

/-- The intersection `{a, c, 1} ∩ {b, c, 1}` strictly contains `{1}` because `c` belongs to both
`filterA` and `filterB`. -/
theorem coe_filterA_inter_filterB_ne_singleton_one :
    (filterA : Set FiveElemDiamondTop) ∩ filterB ≠ {1} := by
  rw [coe_filterA_inter_filterB, one_eq]
  intro h
  have hc : (.c : FiveElemDiamondTop) ∈ ({.one} : Set FiveElemDiamondTop) :=
    h ▸ Set.mem_insert FiveElemDiamondTop.c {FiveElemDiamondTop.one}
  exact absurd (Set.mem_singleton_iff.mp hc) (by decide)

/-- The prime spectrum of `FiveElemDiamondTop` is not exhausted by `{primeA, primeB}` alone, since
`primeOne` (`{1}`) is also a prime filter. -/
theorem primeSpectrum_ne_pair :
    (Set.univ : Set (PrimeSpectrum FiveElemDiamondTop)) ≠ {primeA, primeB} := by
  intro h
  rcases (h ▸ Set.mem_univ primeOne :
      primeOne ∈ ({primeA, primeB} : Set (PrimeSpectrum FiveElemDiamondTop))) with hA | hB
  · exact primeOne_ne_primeA hA
  · exact primeOne_ne_primeB (Set.mem_singleton_iff.mp hB)

/-- Every prime filter of `FiveElemDiamondTop` equals `primeOne`, `primeA`, or `primeB`. -/
theorem eq_primeOne_or_primeA_or_primeB (P : PrimeSpectrum FiveElemDiamondTop) :
    P = primeOne ∨ P = primeA ∨ P = primeB := by
  rcases eq_filterOne_or_filterC_or_filterA_or_filterB_or_filterAll P.asFilter with
    h1 | hC | hA | hB | hAll
  · exact Or.inl (PrimeSpectrum.asFilter_inj.mp h1)
  · exact absurd (hC ▸ P.isPrime) not_filterC_isPrime
  · exact Or.inr (Or.inl (PrimeSpectrum.asFilter_inj.mp hA))
  · exact Or.inr (Or.inr (PrimeSpectrum.asFilter_inj.mp hB))
  · exact absurd (hAll ▸ P.isPrime) not_filterAll_isPrime

/-- The prime spectrum of `FiveElemDiamondTop` consists of the three distinct prime filters
`primeOne`, `primeA`, and `primeB`. -/
theorem primeSpectrum_eq_triple :
    (Set.univ : Set (PrimeSpectrum FiveElemDiamondTop)) = {primeOne, primeA, primeB} := by
  ext P; simpa using eq_primeOne_or_primeA_or_primeB P

/-- Every prime filter `P` of `FiveElemDiamondTop` has stalk germ filter `O(P) = filterOne`
(`{1}`). -/
theorem germsFilter_eq_filterOne (P : PrimeSpectrum FiveElemDiamondTop) :
    P.germsFilter = filterOne := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨u, huP, hux⟩ := PrimeSpectrum.mem_germsFilter_iff.mp hx
  rcases sup_eq_one_iff.mp hux with rfl | rfl
  · exact absurd P.one_mem huP
  · exact mem_filterOne_iff.mpr one_eq

/-- Stalk germ filter evaluation `O({a, c, 1}) = {1}` on `FiveElemDiamondTop`. -/
@[simp, grind =] theorem germsFilter_primeA : primeA.germsFilter = filterOne :=
  germsFilter_eq_filterOne primeA
/-- Stalk germ filter evaluation `O({b, c, 1}) = {1}` on `FiveElemDiamondTop`. -/
@[simp, grind =] theorem germsFilter_primeB : primeB.germsFilter = filterOne :=
  germsFilter_eq_filterOne primeB
/-- Stalk germ filter evaluation `O({1}) = {1}` on `FiveElemDiamondTop`. -/
@[simp, grind =] theorem germsFilter_primeOne : primeOne.germsFilter = filterOne :=
  germsFilter_eq_filterOne primeOne

end FiveElemDiamondTop

/-! ### Section 2: Four-Element Diamond Residuated Lattice (`FourElemDiamond`) -/

/-- The four-element diamond lattice `{0, a, b, 1}` with `0 < a, b < 1` and `a`, `b` incomparable,
equipped with its Boolean residuated lattice structure. -/
inductive FourElemDiamond
  /-- Least element `0`. -/ | zero
  /-- Left atom/coatom `a` strictly between `0` and `1`. -/ | a
  /-- Right atom/coatom `b` strictly between `0` and `1`, complementary to `a`. -/ | b
  /-- Greatest element and multiplicative identity `1`. -/ | one
  deriving DecidableEq

namespace FourElemDiamond

/-- Finite enumeration of the four elements of `FourElemDiamond`. -/
instance instFintype : Fintype FourElemDiamond where
  elems := {.zero, .a, .b, .one}
  complete x := by cases x <;> simp

/-- `FourElemDiamond` has exactly `4` elements. -/
@[simp] theorem card : Fintype.card FourElemDiamond = 4 := rfl
/-- `FourElemDiamond` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial FourElemDiamond := ⟨⟨.zero, .one, by decide⟩⟩

/-- Boolean order comparison on `FourElemDiamond` (`0 < a, b < 1` with `a, b` incomparable). -/
def leBool : FourElemDiamond → FourElemDiamond → Bool
  | .zero, _ => true
  | .a, .a | .a, .one => true
  | .b, .b | .b, .one => true
  | .one, .one => true
  | _, _ => false

/-- Lattice structure on `FourElemDiamond` with `zero < a, b < one` and `a`, `b` complementary
(`a ⊓ b = zero`, `a ⊔ b = one`). -/
instance instLattice : Lattice FourElemDiamond where
  le x y := leBool x y = true
  sup x y := match x, y with
    | .zero, y => y | x, .zero => x | .one, _ => .one | _, .one => .one
    | .a, .a => .a | .b, .b => .b | .a, .b => .one | .b, .a => .one
  inf x y := match x, y with
    | .zero, _ => .zero | _, .zero => .zero | .one, y => y | x, .one => x
    | .a, .a => .a | .b, .b => .b | .a, .b => .zero | .b, .a => .zero
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable `≤` relation on `FourElemDiamond`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : FourElemDiamond → FourElemDiamond → Prop)
  | x, y => inferInstanceAs (Decidable (leBool x y = true))
/-- Decidable `<` relation on `FourElemDiamond`. -/
instance instDecidableLT : DecidableRel ((· < ·) : FourElemDiamond → FourElemDiamond → Prop)
  | x, y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
/-- Bounded order structure on `FourElemDiamond` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder FourElemDiamond where
  top := .one; bot := .zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- The least element `⊥` of `FourElemDiamond` is `zero`. -/
theorem bot_eq : (⊥ : FourElemDiamond) = .zero := rfl
/-- The greatest element `⊤` of `FourElemDiamond` is `one`. -/
theorem top_eq : (⊤ : FourElemDiamond) = .one := rfl
/-- Strict order `zero < a` in `FourElemDiamond`. -/
theorem zero_lt_a : (.zero : FourElemDiamond) < .a := by decide
/-- Strict order `a < one` in `FourElemDiamond`. -/
theorem a_lt_one : (.a : FourElemDiamond) < .one := by decide
/-- Strict order `zero < b` in `FourElemDiamond`. -/
theorem zero_lt_b : (.zero : FourElemDiamond) < .b := by decide
/-- Strict order `b < one` in `FourElemDiamond`. -/
theorem b_lt_one : (.b : FourElemDiamond) < .one := by decide
/-- Incomparability `¬ (a ≤ b)` in `FourElemDiamond`. -/
theorem not_a_le_b : ¬ ((.a : FourElemDiamond) ≤ .b) := by decide
/-- Incomparability `¬ (b ≤ a)` in `FourElemDiamond`. -/
theorem not_b_le_a : ¬ ((.b : FourElemDiamond) ≤ .a) := by decide
/-- Binary meet `a ⊓ b = zero` in `FourElemDiamond`. -/
@[simp, grind =] theorem a_inf_b : (.a : FourElemDiamond) ⊓ .b = .zero := rfl
/-- Binary join `a ⊔ b = one` in `FourElemDiamond`. -/
@[simp, grind =] theorem a_sup_b : (.a : FourElemDiamond) ⊔ .b = .one := rfl

/-- Commutative monoid structure on `FourElemDiamond` with unit `one` and explicit `4 × 4`
monoidal multiplication table. -/
instance instCommMonoid : CommMonoid FourElemDiamond where
  mul x y := match x, y with
    | .zero, _ => .zero
    | .a, .zero => .zero | .a, .a => .a | .a, .b => .zero | .a, .one => .a
    | .b, .zero => .zero | .b, .a => .zero | .b, .b => .b | .b, .one => .b
    | .one, y => y
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- The multiplicative identity `1` of `FourElemDiamond` is `one`. -/
theorem one_eq : (1 : FourElemDiamond) = .one := rfl

/-- Residual implication `⇨` on `FourElemDiamond` given by its explicit `4 × 4` implication
table. -/
instance instHImp : HImp FourElemDiamond where
  himp x y := match x, y with
    | .zero, _ => .one
    | .a, .zero => .b | .a, .a => .one | .a, .b => .b | .a, .one => .one
    | .b, .zero => .a | .b, .a => .a | .b, .b => .one | .b, .one => .one
    | .one, y => y

/-- Commutative residuated lattice structure on `FourElemDiamond`. -/
instance instCommResiduatedLattice : CommResiduatedLattice FourElemDiamond where
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Bounded commutative residuated lattice structure on `FourElemDiamond`. -/
instance instBoundedCommResiduatedLattice : BoundedCommResiduatedLattice FourElemDiamond where
  one_eq_top := rfl

/-- Explicit residuated lattice isomorphism between `FourElemDiamond` and the canonical binary
Boolean product `Bool × Bool`, sending `zero ↦ (false, false)`, `a ↦ (true, false)`,
`b ↦ (false, true)`, and `one ↦ (true, true)`. -/
def equivBoolProd : ResiduatedLatticeEquiv FourElemDiamond (Bool × Bool) where
  toFun
    | .zero => (false, false)
    | .a => (true, false)
    | .b => (false, true)
    | .one => (true, true)
  invFun
    | (false, false) => .zero
    | (true, false) => .a
    | (false, true) => .b
    | (true, true) => .one
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  map_inf' x y := by cases x <;> cases y <;> rfl
  map_sup' x y := by cases x <;> cases y <;> rfl
  map_mul' x y := by cases x <;> cases y <;> rfl
  map_himp' x y := by cases x <;> cases y <;> rfl
  map_bot' := rfl
  map_one' := rfl

@[simp, grind =] theorem equivBoolProd_zero :
    equivBoolProd .zero = (false, false) := rfl
@[simp, grind =] theorem equivBoolProd_a :
    equivBoolProd .a = (true, false) := rfl
@[simp, grind =] theorem equivBoolProd_b :
    equivBoolProd .b = (false, true) := rfl
@[simp, grind =] theorem equivBoolProd_one :
    equivBoolProd .one = (true, true) := rfl
@[simp, grind =] theorem equivBoolProd_symm_apply (b₁ b₂ : Bool) :
    equivBoolProd.symm (b₁, b₂) = match b₁, b₂ with
      | false, false => .zero | true, false => .a | false, true => .b | true, true => .one := by
  cases b₁ <;> cases b₂ <;> rfl

/-- The least filter `{1}` on `FourElemDiamond`. -/
def filterOne : ResiduatedFilter FourElemDiamond := ⊥
/-- Definitional unfolding of `FourElemDiamond.filterOne`. -/
theorem filterOne_def : filterOne = (⊥ : ResiduatedFilter FourElemDiamond) := rfl
/-- The principal filter `{a, 1}` generated by `a` in `FourElemDiamond`. -/
def filterA : ResiduatedFilter FourElemDiamond := ResiduatedFilter.principal .a
/-- Definitional unfolding of `FourElemDiamond.filterA`. -/
theorem filterA_def : filterA = ResiduatedFilter.principal (.a : FourElemDiamond) := rfl
/-- The principal filter `{b, 1}` generated by `b` in `FourElemDiamond`. -/
def filterB : ResiduatedFilter FourElemDiamond := ResiduatedFilter.principal .b
/-- Definitional unfolding of `FourElemDiamond.filterB`. -/
theorem filterB_def : filterB = ResiduatedFilter.principal (.b : FourElemDiamond) := rfl
/-- The improper filter `⊤` consisting of all elements of `FourElemDiamond`. -/
def filterAll : ResiduatedFilter FourElemDiamond := ⊤
/-- Definitional unfolding of `FourElemDiamond.filterAll`. -/
theorem filterAll_def : filterAll = (⊤ : ResiduatedFilter FourElemDiamond) := rfl

@[simp, grind =] theorem mem_filterOne_iff {x : FourElemDiamond} :
    x ∈ filterOne ↔ x = .one := Iff.rfl
@[simp, grind =] theorem mem_filterA_iff {x : FourElemDiamond} :
    x ∈ filterA ↔ x = .a ∨ x = .one := by
  rw [filterA_def, mem_principal_iff_le_of_idempotent rfl]; cases x <;> decide
@[simp, grind =] theorem mem_filterB_iff {x : FourElemDiamond} :
    x ∈ filterB ↔ x = .b ∨ x = .one := by
  rw [filterB_def, mem_principal_iff_le_of_idempotent rfl]; cases x <;> decide
@[simp] theorem mem_filterAll (x : FourElemDiamond) : x ∈ filterAll := trivial

/-- Underlying set of `filterOne` is `{one}`. -/
@[simp, grind =] theorem coe_filterOne : (filterOne : Set FourElemDiamond) = {.one} := rfl
/-- Underlying set of `filterA` is `{a, one}`. -/
@[simp, grind =] theorem coe_filterA : (filterA : Set FourElemDiamond) = {.a, .one} := by
  ext x; simp
/-- Underlying set of `filterB` is `{b, one}`. -/
@[simp, grind =] theorem coe_filterB : (filterB : Set FourElemDiamond) = {.b, .one} := by
  ext x; simp
/-- Underlying set of `filterAll` is `Set.univ`. -/
@[simp, grind =] theorem coe_filterAll : (filterAll : Set FourElemDiamond) = Set.univ := rfl

/-- Every filter of `FourElemDiamond` is one of `filterOne`, `filterA`, `filterB`, or
`filterAll`. -/
theorem eq_filterOne_or_filterA_or_filterB_or_filterAll (F : ResiduatedFilter FourElemDiamond) :
    F = filterOne ∨ F = filterA ∨ F = filterB ∨ F = filterAll := by
  have h1 : (.one : FourElemDiamond) ∈ F := F.one_mem
  by_cases h0 : (.zero : FourElemDiamond) ∈ F
  · exact Or.inr (Or.inr (Or.inr (ResiduatedFilter.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ F.mem_of_le h0 (by cases x <;> decide)⟩)))
  · by_cases ha : (.a : FourElemDiamond) ∈ F
    · have hb : (.b : FourElemDiamond) ∉ F := fun hb ↦ h0 (F.mul_mem ha hb)
      exact Or.inr (Or.inl (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, h1]))
    · by_cases hb : (.b : FourElemDiamond) ∈ F
      · exact Or.inr (Or.inr (Or.inl
          (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, h1])))
      · exact Or.inl (ResiduatedFilter.ext fun x ↦ by cases x <;> simp [h0, ha, hb, h1])

/-- The complete set of filters of `FourElemDiamond` is
`{filterOne, filterA, filterB, filterAll}`. -/
theorem filters_univ :
    (Set.univ : Set (ResiduatedFilter FourElemDiamond)) =
      {filterOne, filterA, filterB, filterAll} := by
  ext F; simpa using eq_filterOne_or_filterA_or_filterB_or_filterAll F

/-- All four filters `filterOne`, `filterA`, `filterB`, `filterAll` of `FourElemDiamond` are
pairwise distinct. -/
theorem nodup_filters :
    ([filterOne, filterA, filterB, filterAll] : List (ResiduatedFilter FourElemDiamond)).Nodup :=
  by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨(filter_ne_of_mem_notMem (x := .a) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .b) (by simp) (by simp)).symm,
      (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩,
    ⟨filter_ne_of_mem_notMem (x := .a) (by simp) (by simp),
      (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩,
    (filter_ne_of_mem_notMem (x := .zero) (by simp) (by simp)).symm⟩

/-- The least filter `filterOne` (`{1}`) of `FourElemDiamond` is not prime because
`a ⊔ b = 1 ∈ filterOne` while `a ∉ filterOne` and `b ∉ filterOne`. -/
theorem not_filterOne_isPrime : ¬ filterOne.IsPrime := fun h ↦ by
  have hab := h.mem_or_mem (show (.a : FourElemDiamond) ⊔ .b ∈ filterOne by simp)
  simp at hab

/-- The filter `filterA` (`{a, 1}`) of `FourElemDiamond` is prime. -/
theorem filterA_isPrime : filterA.IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq], fun {x y} hxy ↦ ?_⟩
  rw [mem_filterA_iff] at hxy ⊢; rw [mem_filterA_iff]
  revert hxy; cases x <;> cases y <;> decide

/-- The filter `filterB` (`{b, 1}`) of `FourElemDiamond` is prime. -/
theorem filterB_isPrime : filterB.IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq], fun {x y} hxy ↦ ?_⟩
  rw [mem_filterB_iff] at hxy ⊢; rw [mem_filterB_iff]
  revert hxy; cases x <;> cases y <;> decide

/-- The improper filter `filterAll` (`⊤`) of `FourElemDiamond` is not prime. -/
theorem not_filterAll_isPrime : ¬ filterAll.IsPrime := by
  rw [filterAll_def]; exact ResiduatedFilter.not_isPrime_top

/-- Bundled point `{a, 1}` of `PrimeSpectrum FourElemDiamond`. -/
def primeA : PrimeSpectrum FourElemDiamond := ⟨filterA, filterA_isPrime⟩
/-- Definitional unfolding of `FourElemDiamond.primeA`. -/
theorem primeA_def : primeA = ⟨filterA, filterA_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeA : primeA.asFilter = filterA := rfl
@[simp, grind =] theorem mem_primeA_iff {x : FourElemDiamond} :
    x ∈ primeA ↔ x = .a ∨ x = .one := mem_filterA_iff
/-- Bundled point `{b, 1}` of `PrimeSpectrum FourElemDiamond`. -/
def primeB : PrimeSpectrum FourElemDiamond := ⟨filterB, filterB_isPrime⟩
/-- Definitional unfolding of `FourElemDiamond.primeB`. -/
theorem primeB_def : primeB = ⟨filterB, filterB_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeB : primeB.asFilter = filterB := rfl
@[simp, grind =] theorem mem_primeB_iff {x : FourElemDiamond} :
    x ∈ primeB ↔ x = .b ∨ x = .one := mem_filterB_iff
/-- `primeA` and `primeB` are distinct points of `PrimeSpectrum FourElemDiamond`. -/
theorem primeA_ne_primeB : primeA ≠ primeB :=
  primeSpectrum_ne_of_mem_notMem (x := .a) (by simp) (by simp)
/-- Both prime filters `primeA` and `primeB` of `FourElemDiamond` are distinct. -/
theorem nodup_primes : ([primeA, primeB] : List (PrimeSpectrum FourElemDiamond)).Nodup := by
  simp [primeA_ne_primeB]
/-- Every prime filter of `FourElemDiamond` equals `primeA` or `primeB`. -/
theorem eq_primeA_or_primeB (P : PrimeSpectrum FourElemDiamond) : P = primeA ∨ P = primeB := by
  rcases eq_filterOne_or_filterA_or_filterB_or_filterAll P.asFilter with h1 | hA | hB | hAll
  · exact absurd (h1 ▸ P.isPrime) not_filterOne_isPrime
  · exact Or.inl (PrimeSpectrum.asFilter_inj.mp hA)
  · exact Or.inr (PrimeSpectrum.asFilter_inj.mp hB)
  · exact absurd (hAll ▸ P.isPrime) not_filterAll_isPrime
/-- The prime spectrum of `FourElemDiamond` consists precisely of `primeA` and `primeB`. -/
theorem primeSpectrum_eq_pair :
    (Set.univ : Set (PrimeSpectrum FourElemDiamond)) = {primeA, primeB} := by
  ext P; simpa using eq_primeA_or_primeB P
/-- Stalk germ filter evaluation `O({a, 1}) = {a, 1}` on `FourElemDiamond`. -/
@[simp, grind =] theorem germsFilter_primeA : primeA.germsFilter = filterA := by
  refine le_antisymm primeA.germsFilter_le ?_
  rw [filterA_def, ResiduatedFilter.principal_le_iff]
  exact PrimeSpectrum.mem_germsFilter_iff.mpr ⟨.b, by simp, rfl⟩
/-- Stalk germ filter evaluation `O({b, 1}) = {b, 1}` on `FourElemDiamond`. -/
@[simp, grind =] theorem germsFilter_primeB : primeB.germsFilter = filterB := by
  refine le_antisymm primeB.germsFilter_le ?_
  rw [filterB_def, ResiduatedFilter.principal_le_iff]
  exact PrimeSpectrum.mem_germsFilter_iff.mpr ⟨.a, by simp, rfl⟩
end FourElemDiamond

/-! ### Section 3: Three-Element Łukasiewicz Chain and Non-Idempotent Non-Linear Product -/

/-- The three-element Łukasiewicz chain `zero < mid < one` with nilpotent intermediate element
`mid * mid = zero`. -/
inductive ThreeElemLukasiewicz
  /-- Least element `0`. -/ | zero
  /-- Nilpotent intermediate element `mid` satisfying `mid * mid = zero`. -/ | mid
  /-- Greatest element and multiplicative identity `1`. -/ | one
  deriving DecidableEq

namespace ThreeElemLukasiewicz

/-- Finite enumeration of the three elements of `ThreeElemLukasiewicz`. -/
instance instFintype : Fintype ThreeElemLukasiewicz where
  elems := {.zero, .mid, .one}
  complete x := by cases x <;> simp

/-- `ThreeElemLukasiewicz` has exactly `3` elements. -/
@[simp] theorem card : Fintype.card ThreeElemLukasiewicz = 3 := rfl
/-- `ThreeElemLukasiewicz` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial ThreeElemLukasiewicz := ⟨⟨.zero, .one, by decide⟩⟩

/-- Boolean order comparison on the three-element chain `zero < mid < one`. -/
def leBool : ThreeElemLukasiewicz → ThreeElemLukasiewicz → Bool
  | .zero, _ => true
  | .mid, .mid | .mid, .one => true
  | .one, .one => true
  | _, _ => false

/-- Lattice structure on the three-element chain `zero < mid < one`. -/
instance instLattice : Lattice ThreeElemLukasiewicz where
  le x y := leBool x y = true
  sup x y := match x, y with
    | .zero, y => y | x, .zero => x | .one, _ => .one | _, .one => .one | .mid, .mid => .mid
  inf x y := match x, y with
    | .zero, _ => .zero | _, .zero => .zero | .one, y => y | x, .one => x | .mid, .mid => .mid
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable `≤` relation on `ThreeElemLukasiewicz`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : ThreeElemLukasiewicz → ThreeElemLukasiewicz → Prop)
  | x, y => inferInstanceAs (Decidable (leBool x y = true))
/-- Decidable `<` relation on `ThreeElemLukasiewicz`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : ThreeElemLukasiewicz → ThreeElemLukasiewicz → Prop)
  | x, y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
/-- Bounded order structure on `ThreeElemLukasiewicz` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder ThreeElemLukasiewicz where
  top := .one; bot := .zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- The least element `⊥` of `ThreeElemLukasiewicz` is `zero`. -/
theorem bot_eq : (⊥ : ThreeElemLukasiewicz) = .zero := rfl
/-- The greatest element `⊤` of `ThreeElemLukasiewicz` is `one`. -/
theorem top_eq : (⊤ : ThreeElemLukasiewicz) = .one := rfl
/-- Strict order `zero < mid` in `ThreeElemLukasiewicz`. -/
theorem zero_lt_mid : (.zero : ThreeElemLukasiewicz) < .mid := by decide
/-- Strict order `mid < one` in `ThreeElemLukasiewicz`. -/
theorem mid_lt_one : (.mid : ThreeElemLukasiewicz) < .one := by decide

/-- Commutative monoid structure on `ThreeElemLukasiewicz` given by Łukasiewicz conjunction
(`mid * mid = zero`, `one * y = y`). -/
instance instCommMonoid : CommMonoid ThreeElemLukasiewicz where
  mul x y := match x, y with
    | .zero, _ => .zero | _, .zero => .zero
    | .mid, .mid => .zero | .mid, .one => .mid
    | .one, y => y
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- The multiplicative identity `1` of `ThreeElemLukasiewicz` is `one`. -/
theorem one_eq : (1 : ThreeElemLukasiewicz) = .one := rfl
/-- Łukasiewicz nilpotence `mid * mid = zero` in `ThreeElemLukasiewicz`. -/
@[simp, grind =] theorem mid_mul_mid : (.mid : ThreeElemLukasiewicz) * .mid = .zero := rfl
/-- Lattice idempotence `mid ⊓ mid = mid` in `ThreeElemLukasiewicz`. -/
@[simp, grind =] theorem mid_inf_mid : (.mid : ThreeElemLukasiewicz) ⊓ .mid = .mid := rfl
/-- Non-idempotence of `mid` in `ThreeElemLukasiewicz`: `mid * mid ≠ mid`. -/
theorem mid_mul_mid_ne_mid : (.mid : ThreeElemLukasiewicz) * .mid ≠ .mid := by decide
/-- Monoidal multiplication differs from lattice meet at `mid`: `mid * mid ≠ mid ⊓ mid`. -/
theorem mid_mul_mid_ne_mid_inf_mid :
    (.mid : ThreeElemLukasiewicz) * .mid ≠ .mid ⊓ .mid := by decide

/-- Wajsberg residual implication `⇨` on `ThreeElemLukasiewicz` (`mid ⇨ zero = mid`). -/
instance instHImp : HImp ThreeElemLukasiewicz where
  himp x y := match x, y with
    | .zero, _ => .one
    | .mid, .zero => .mid | .mid, .mid => .one | .mid, .one => .one
    | .one, y => y

/-- Commutative residuated lattice structure on `ThreeElemLukasiewicz`. -/
instance instCommResiduatedLattice : CommResiduatedLattice ThreeElemLukasiewicz where
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Bounded commutative residuated lattice structure on `ThreeElemLukasiewicz`. -/
instance instBoundedCommResiduatedLattice : BoundedCommResiduatedLattice ThreeElemLukasiewicz where
  one_eq_top := rfl

/-- The least filter `⊥` (`{one}`) of `ThreeElemLukasiewicz` is prime. -/
theorem bot_isPrime : (⊥ : ResiduatedFilter ThreeElemLukasiewicz).IsPrime := by
  rw [ResiduatedFilter.isPrime_iff, ResiduatedFilter.isProper_iff_bot_notMem]
  refine ⟨by simp [bot_eq, one_eq], fun {x y} hxy ↦ ?_⟩
  rw [ResiduatedFilter.mem_bot, one_eq] at hxy ⊢; rw [ResiduatedFilter.mem_bot, one_eq]
  revert hxy; cases x <;> cases y <;> decide

/-- The unique prime filter `{one}` of `ThreeElemLukasiewicz` bundled in `PrimeSpectrum`. -/
def primeBot : PrimeSpectrum ThreeElemLukasiewicz := ⟨⊥, bot_isPrime⟩
/-- Definitional unfolding of `ThreeElemLukasiewicz.primeBot`. -/
theorem primeBot_def : primeBot = ⟨⊥, bot_isPrime⟩ := rfl
@[simp, grind =] theorem asFilter_primeBot : primeBot.asFilter = ⊥ := rfl
@[simp, grind =] theorem mem_primeBot_iff {x : ThreeElemLukasiewicz} :
    x ∈ primeBot ↔ x = .one := Iff.rfl

/-- First coordinate projection morphism on `ThreeElemLukasiewicz × ThreeElemLukasiewicz`. -/
def fstHom :
    ResiduatedLatticeHom (ThreeElemLukasiewicz × ThreeElemLukasiewicz) ThreeElemLukasiewicz :=
  ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
@[simp, grind =] theorem fstHom_apply (p : ThreeElemLukasiewicz × ThreeElemLukasiewicz) :
    fstHom p = p.1 := rfl
/-- Second coordinate projection morphism on `ThreeElemLukasiewicz × ThreeElemLukasiewicz`. -/
def sndHom :
    ResiduatedLatticeHom (ThreeElemLukasiewicz × ThreeElemLukasiewicz) ThreeElemLukasiewicz :=
  ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
@[simp, grind =] theorem sndHom_apply (p : ThreeElemLukasiewicz × ThreeElemLukasiewicz) :
    sndHom p = p.2 := rfl
/-- Prime filter `{p | p.1 = one}` on `ThreeElemLukasiewicz × ThreeElemLukasiewicz` obtained by
pulling back `primeBot` along `fstHom`. -/
def primeFst : PrimeSpectrum (ThreeElemLukasiewicz × ThreeElemLukasiewicz) :=
  PrimeSpectrum.comap fstHom primeBot
/-- Definitional unfolding of `ThreeElemLukasiewicz.primeFst`. -/
theorem primeFst_def : primeFst = PrimeSpectrum.comap fstHom primeBot := rfl
@[simp, grind =] theorem mem_primeFst_iff {p : ThreeElemLukasiewicz × ThreeElemLukasiewicz} :
    p ∈ primeFst ↔ p.1 = .one := Iff.rfl
/-- Prime filter `{p | p.2 = one}` on `ThreeElemLukasiewicz × ThreeElemLukasiewicz` obtained by
pulling back `primeBot` along `sndHom`. -/
def primeSnd : PrimeSpectrum (ThreeElemLukasiewicz × ThreeElemLukasiewicz) :=
  PrimeSpectrum.comap sndHom primeBot
/-- Definitional unfolding of `ThreeElemLukasiewicz.primeSnd`. -/
theorem primeSnd_def : primeSnd = PrimeSpectrum.comap sndHom primeBot := rfl
@[simp, grind =] theorem mem_primeSnd_iff {p : ThreeElemLukasiewicz × ThreeElemLukasiewicz} :
    p ∈ primeSnd ↔ p.2 = .one := Iff.rfl
/-- `primeFst` and `primeSnd` are distinct prime filters on
`ThreeElemLukasiewicz × ThreeElemLukasiewicz`. -/
theorem primeFst_ne_primeSnd : primeFst ≠ primeSnd :=
  primeSpectrum_ne_of_mem_notMem (x := (.one, .zero)) (by simp) (by simp)

/-- The stalk germ filter `O(primeFst)` coincides with `primeFst.asFilter`. -/
@[simp, grind =] theorem germsFilter_primeFst : primeFst.germsFilter = primeFst.asFilter := by
  refine le_antisymm primeFst.germsFilter_le fun p hp ↦ ?_
  have hp1 : p.1 = .one := mem_primeFst_iff.mp hp
  refine PrimeSpectrum.mem_germsFilter_iff.mpr ⟨(.zero, .one), by simp, ?_⟩
  ext
  · change (.zero : ThreeElemLukasiewicz) ⊔ p.1 = .one; rw [hp1]; rfl
  · change (.one : ThreeElemLukasiewicz) ⊔ p.2 = .one; cases p.2 <;> rfl

/-- The stalk germ filter `O(primeSnd)` coincides with `primeSnd.asFilter`. -/
@[simp, grind =] theorem germsFilter_primeSnd : primeSnd.germsFilter = primeSnd.asFilter := by
  refine le_antisymm primeSnd.germsFilter_le fun p hp ↦ ?_
  have hp2 : p.2 = .one := mem_primeSnd_iff.mp hp
  refine PrimeSpectrum.mem_germsFilter_iff.mpr ⟨(.one, .zero), by simp, ?_⟩
  ext
  · change (.one : ThreeElemLukasiewicz) ⊔ p.1 = .one; cases p.1 <;> rfl
  · change (.zero : ThreeElemLukasiewicz) ⊔ p.2 = .one; rw [hp2]; rfl

/-- The stalk germ filter `primeFst.germsFilter` strictly exceeds `⊥`. -/
theorem bot_lt_germsFilter_primeFst : ⊥ < primeFst.germsFilter := by
  refine bot_le.lt_of_ne' fun hbot ↦ ?_
  have hmem : ((.one, .zero) : ThreeElemLukasiewicz × ThreeElemLukasiewicz) ∈
      primeFst.germsFilter := by rw [germsFilter_primeFst]; simp
  rw [hbot, ResiduatedFilter.mem_bot] at hmem
  exact absurd (congrArg Prod.snd hmem : (.zero : ThreeElemLukasiewicz) = .one) (by decide)

/-- The stalk germ filter `primeSnd.germsFilter` strictly exceeds `⊥`. -/
theorem bot_lt_germsFilter_primeSnd : ⊥ < primeSnd.germsFilter := by
  refine bot_le.lt_of_ne' fun hbot ↦ ?_
  have hmem : ((.zero, .one) : ThreeElemLukasiewicz × ThreeElemLukasiewicz) ∈
      primeSnd.germsFilter := by rw [germsFilter_primeSnd]; simp
  rw [hbot, ResiduatedFilter.mem_bot] at hmem
  exact absurd (congrArg Prod.fst hmem : (.zero : ThreeElemLukasiewicz) = .one) (by decide)

/-- Non-idempotence of `ThreeElemLukasiewicz × ThreeElemLukasiewicz`, witnessed by `(mid, mid)`. -/
theorem prod_exists_mul_self_ne :
    ∃ x : ThreeElemLukasiewicz × ThreeElemLukasiewicz, x * x ≠ x :=
  ⟨(.mid, .mid), fun h ↦ mid_mul_mid_ne_mid (congrArg Prod.fst h)⟩

/-- Non-linearity of the order on `ThreeElemLukasiewicz × ThreeElemLukasiewicz`, witnessed by the
incomparable pair `(one, zero)` and `(zero, one)`. -/
theorem prod_exists_incomparable :
    ∃ x y : ThreeElemLukasiewicz × ThreeElemLukasiewicz, ¬ x ≤ y ∧ ¬ y ≤ x :=
  ⟨(.one, .zero), (.zero, .one), fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.2 (by decide)⟩

/-- The binary product `ThreeElemLukasiewicz × ThreeElemLukasiewicz` is a non-idempotent,
non-linearly ordered bounded commutative residuated lattice possessing at least two distinct prime
filters whose stalk germ filters strictly exceed `⊥`. -/
theorem prod_nonidempotent_nonlinear_two_primes :
    (∃ x : ThreeElemLukasiewicz × ThreeElemLukasiewicz, x * x ≠ x) ∧
    (∃ x y : ThreeElemLukasiewicz × ThreeElemLukasiewicz, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
    ∃ P Q : PrimeSpectrum (ThreeElemLukasiewicz × ThreeElemLukasiewicz),
      P ≠ Q ∧ ⊥ < P.germsFilter ∧ ⊥ < Q.germsFilter :=
  ⟨prod_exists_mul_self_ne, prod_exists_incomparable,
    primeFst, primeSnd, primeFst_ne_primeSnd,
    bot_lt_germsFilter_primeFst, bot_lt_germsFilter_primeSnd⟩

end ThreeElemLukasiewicz

end Papers.arxiv_2211_15922
