module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Extensions of $n$-ary prime
   hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring",
   arXiv:2205.15318, https://arxiv.org/abs/2205.15318. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Nary.Hyperideal
public import PaperLib.Algebra.Hyperstructure.Nary.Model
public import Mathlib.Algebra.Ring.Int.Defs
public import Papers.arxiv_2205_15318.PrimeRadical
public import Papers.arxiv_2205_15318.Constructions
public import Papers.arxiv_2205_15318.SPrime
public import Papers.arxiv_2205_15318.SPrimary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Joint Non-Vacuity Witnesses, and Errata Counterexamples

This module formalizes the concrete examples from Sections 3–4 of `arXiv:2205.15318`, provides
valid unital separating and joint-satisfiability witnesses on `DiscreteHyper ℤ` and the sign
hyperfield `Sign33`, and gives compiling counterexamples for the source discrepancies documented in
`README.md#formalization-notes`:

1. **Example `\ref{ex}` (`Ex33`, lines 225–233, 411–413) & `Sign33`**: verifies that the 3-element
   structure `(Ex33, f, g)` forms a canonical 3-ary hypergroup and commutative 3-ary semigroup with
   `0` and `1`, but fails distributivity (`ex33_not_distributive`), while `P = {0, 2}` fails to be
   a subhypergroup (`ex33_pair02_not_subhypergroup`) and fails disjointness from `S = {1, 2}`
   (`ex33_pair02_not_disjoint`). On the corrected 3-ary sign hyperfield `Sign33` (setting
   `g(1,2,2) = 1`), `UnitalCommKrasnerMNHyperring Sign33 3 3` holds and `⊥ = {0}` is 3-ary
   `S`-prime and `S`-primary.
2. **Example 2 (`Ex24`, lines 235–251)**: constructs the 4-element `CommKrasnerMNHyperring`
   `Ex24`, verifies `S = {2, 3}` is 4-ary multiplicative and `zeroIdeal` is not 4-ary prime, and
   proves `Ex24` has no multiplicative scalar identity `1_R` (`ex24_no_one`, line 250).
3. **Unital separating & joint-satisfiability witnesses (`DiscreteHyper ℤ` at `(2,3)`)**: exhibits
   `I = span {⟨6⟩}` with `S = {2^k}` (`IsNarySPrime S I ∧ ¬ IsNaryPrime I`) and `I = span {⟨12⟩}`
   with `S = {3^k}` (`IsNarySPrimary S I ∧ ¬ IsNaryPrimary I ∧ ¬ IsNarySPrime S I`), along
   with joint witnesses for the localization theorems.
4. **Existential-index primary / $S$-primary errata (lines 201, 409)**: proves on
   `DiscreteHyper ℤ` at `(2,3)` that `I = span {⟨12⟩}` satisfies both existential-index primary
   (`IsNaryPrimaryExist`) and existential-index `{1}`-primary (`IsNarySPrimaryExist {1}`), yet
   its radical `span {⟨6⟩}` fails primeness and `{1}`-primeness (breaking Theorem 4.28 and
   Section 4's radical theorem), and `I` fails universal `IsNaryPrimary` and `IsNarySPrimary {1}`.
5. **Quotient `\ref{51}` $\bar{S}$ erratum (line 335)**: on `DiscreteHyper ℤ` at `(3,3)` with
   `J = ⊥` and `S = {1}`, proves the literal `paperQuotS` formula
   `{f(s₁, J, s₃) | s₁, s₃ ∈ S} = {mk ⊥ ⟨2⟩}` is not 3-ary multiplicative
   (`paperQuotS_not_isNaryMultiplicative`).

## Main declarations

- `Ex33`, `ex33_not_distributive`, `ex33_pair02_not_subhypergroup`, `ex33_pair02_not_disjoint`.
- `Sign33`, `sign33_S_isNaryMultiplicative`, `sign33_bot_isNarySPrime`,
  `sign33_bot_isNarySPrimary`.
- `Ex24`, `Ex24.zeroIdeal`, `ex24_S_isNaryMultiplicative`, `ex24_zeroIdeal_not_prime`,
  `ex24_no_one`.
- `int23_span6_isNarySPrime_not_isNaryPrime`, `int23_span12_isNarySPrimary_not_isNaryPrimary`,
  `int23_span12_localization_witness`.
- `IsNaryPrimaryExist`, `IsNarySPrimaryExist`, `int23_span12_isNaryPrimaryExistStrong`,
  `int23_span12_isNarySPrimaryExist_one`, `int23_span12_radical_not_isNaryPrime`,
  `int23_span12_not_isNarySPrimary_one`.
- `paperQuotS`, `paperQuotS_not_isNaryMultiplicative`, `canonicalQuotS_isNaryMultiplicative`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15318

open Hyperstructure.Nary
open PaperLib.Hyperstructure.Nary

/-! ### Section 1: Example `\ref{ex}` (`Ex33`) and Corrected Sign Hyperfield (`Sign33`) -/

/-- Three-element carrier `{0, 1, 2}` from Example `\ref{ex}` (`main.tex` line 225). -/
inductive Ex33
  | zero : Ex33
  | one : Ex33
  | two : Ex33
  deriving DecidableEq

namespace Ex33

instance instOne : One Ex33 := ⟨.one⟩

/-- Binary sign-hyperfield addition generating the 3-ary hyperaddition of `Ex33`. -/
def sum2 : Ex33 → Ex33 → Set Ex33
  | .zero, y => {y}
  | x, .zero => {x}
  | .one, .one => {.one}
  | .two, .two => {.two}
  | .one, .two => Set.univ
  | .two, .one => Set.univ

/-- Additive inverse operation on `Ex33` (`-0 = 0, -1 = 2, -2 = 1`). -/
def negOp : Ex33 → Ex33
  | .zero => .zero
  | .one => .two
  | .two => .one

private lemma sum2_total (a b : Ex33) : (sum2 a b).Nonempty := by
  cases a <;> cases b <;> first | exact ⟨_, rfl⟩ | exact ⟨.zero, trivial⟩

private lemma sum2_comm (a b : Ex33) : sum2 a b = sum2 b a := by
  cases a <;> cases b <;> rfl

private lemma iUnion_ex33 (P : Ex33 → Set Ex33) :
    (⋃ u : Ex33, P u) = P .zero ∪ P .one ∪ P .two := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_union]
  exact ⟨fun ⟨u, hu⟩ ↦ by cases u with
      | zero => exact .inl (.inl hu)
      | one => exact .inl (.inr hu)
      | two => exact .inr hu,
    fun h ↦ h.elim (fun h' ↦ h'.elim (⟨.zero, ·⟩) (⟨.one, ·⟩)) (⟨.two, ·⟩)⟩

private lemma triple_eq_univ : ({Ex33.two, .one, .zero} : Set Ex33) = Set.univ := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  cases z
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  · exact .inl rfl

private lemma sum2_assoc (a b c : Ex33) :
    (⋃ u ∈ sum2 a b, sum2 u c) = ⋃ v ∈ sum2 b c, sum2 a v := by
  cases a <;> cases b <;> cases c <;>
    simp [sum2, iUnion_ex33, triple_eq_univ]

private lemma sum2_zero (a : Ex33) : sum2 a .zero = {a} := by cases a <;> rfl
private lemma zero_sum2 (a : Ex33) : sum2 .zero a = {a} := by cases a <;> rfl

private lemma sum2_rev (a b z : Ex33) : z ∈ sum2 a b ↔ a ∈ sum2 z (negOp b) := by
  cases a <;> cases b <;> cases z <;> simp [sum2, negOp]

private lemma sum2_neg (a b z : Ex33) : negOp z ∈ sum2 (negOp a) (negOp b) ↔ z ∈ sum2 a b := by
  cases a <;> cases b <;> cases z <;> simp [sum2, negOp]

/-- Binary multiplication generating the 3-ary multiplication of `Ex33` (`g(1,2,2) = 2`). -/
def mul2 : Ex33 → Ex33 → Ex33
  | .zero, _ => .zero
  | _, .zero => .zero
  | .two, _ => .two
  | _, .two => .two
  | .one, .one => .one

private lemma mul2_comm (a b : Ex33) : mul2 a b = mul2 b a := by
  cases a <;> cases b <;> rfl

private lemma mul2_assoc (a b c : Ex33) : mul2 (mul2 a b) c = mul2 a (mul2 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma hadd_perm_pair01 (a b c : Ex33) :
    (⋃ u ∈ sum2 a b, sum2 u c) = ⋃ u ∈ sum2 b a, sum2 u c := by rw [sum2_comm a b]

private lemma hadd_perm_pair12 (a b c : Ex33) :
    (⋃ u ∈ sum2 a b, sum2 u c) = ⋃ u ∈ sum2 a c, sum2 u b := by
  rw [sum2_assoc, sum2_comm b c, ← sum2_assoc]

private lemma fin3_perm_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases a0 : σ 0 with ⟨k0, hk0⟩
  rcases a1 : σ 1 with ⟨k1, hk1⟩
  rcases a2 : σ 2 with ⟨k2, hk2⟩
  have hne01 : k0 ≠ k1 := fun h ↦ h01 (by rw [a0, a1]; exact Fin.ext h)
  have hne02 : k0 ≠ k2 := fun h ↦ h02 (by rw [a0, a2]; exact Fin.ext h)
  have hne12 : k1 ≠ k2 := fun h ↦ h12 (by rw [a1, a2]; exact Fin.ext h)
  have hc : (k0 = 0 ∧ k1 = 1 ∧ k2 = 2) ∨ (k0 = 0 ∧ k1 = 2 ∧ k2 = 1) ∨
      (k0 = 1 ∧ k1 = 0 ∧ k2 = 2) ∨ (k0 = 1 ∧ k1 = 2 ∧ k2 = 0) ∨
      (k0 = 2 ∧ k1 = 0 ∧ k2 = 1) ∨ (k0 = 2 ∧ k1 = 1 ∧ k2 = 0) := by omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))

instance instCanonicalNaryHypergroup : CanonicalNaryHypergroup Ex33 3 where
  zero := .zero
  neg := negOp
  hadd v := ⋃ u ∈ sum2 (v 0) (v 1), sum2 u (v 2)
  hadd_total v := by
    obtain ⟨u, hu⟩ := sum2_total (v 0) (v 1)
    obtain ⟨z, hz⟩ := sum2_total u (v 2)
    exact ⟨z, Set.mem_biUnion hu hz⟩
  hadd_assoc i j v := by
    let hop : (Fin 3 → Ex33) → Set Ex33 := fun w ↦ ⋃ u ∈ sum2 (w 0) (w 1), sum2 u (w 2)
    let fold5 : Set Ex33 :=
      ⋃ w ∈ (⋃ u ∈ (⋃ t ∈ sum2 (v 0) (v 1), sum2 t (v 2)), sum2 u (v 3)), sum2 w (v 4)
    have hnest : ∀ k : Fin 3, NaryHyperop.nestAt hop k v = fold5 := by
      intro k
      match k with
      | ⟨0, _⟩ =>
        ext z
        simp only [NaryHyperop.mem_nestAt_iff, hop, NaryHyperop.slice_apply,
          NaryHyperop.splice_def, Set.mem_iUnion, exists_prop, fold5]
        exact ⟨fun ⟨y, ⟨t, ht, hty⟩, ⟨u, huy, huz⟩⟩ ↦ ⟨u, ⟨y, ⟨t, ht, hty⟩, huy⟩, huz⟩,
          fun ⟨u, ⟨y, ⟨t, ht, hty⟩, huy⟩, huz⟩ ↦ ⟨y, ⟨t, ht, hty⟩, ⟨u, huy, huz⟩⟩⟩
      | ⟨1, _⟩ =>
        have hstep : NaryHyperop.nestAt hop ⟨1, by decide⟩ v =
            ⋃ y ∈ (⋃ s ∈ sum2 (v 1) (v 2), sum2 s (v 3)), ⋃ u ∈ sum2 (v 0) y, sum2 u (v 4) := by
          ext z; simp only [NaryHyperop.mem_nestAt_iff, hop, NaryHyperop.slice_apply,
            NaryHyperop.splice_def, Set.mem_iUnion, exists_prop]; rfl
        rw [hstep]
        ext z
        simp only [fold5, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨y, ⟨s, hs, hsy⟩, u, huy, huz⟩
          have h1 : u ∈ ⋃ t ∈ sum2 (v 0) (v 1), ⋃ r ∈ sum2 (v 2) (v 3), sum2 t r := by
            have ha : u ∈ ⋃ y' ∈ sum2 s (v 3), sum2 (v 0) y' := Set.mem_biUnion hsy huy
            rw [← sum2_assoc] at ha
            rcases Set.mem_iUnion₂.mp ha with ⟨a, ha', hau⟩
            have hb : a ∈ ⋃ s' ∈ sum2 (v 1) (v 2), sum2 (v 0) s' := Set.mem_biUnion hs ha'
            rw [← sum2_assoc] at hb
            rcases Set.mem_iUnion₂.mp hb with ⟨t, ht, hta⟩
            have hc : u ∈ ⋃ a' ∈ sum2 t (v 2), sum2 a' (v 3) := Set.mem_biUnion hta hau
            rw [sum2_assoc] at hc
            rcases Set.mem_iUnion₂.mp hc with ⟨r, hr, htr⟩
            exact Set.mem_biUnion ht (Set.mem_biUnion hr htr)
          rcases Set.mem_iUnion₂.mp h1 with ⟨t, ht, htr⟩
          rw [← sum2_assoc] at htr
          rcases Set.mem_iUnion₂.mp htr with ⟨a, ha, hau⟩
          exact ⟨u, ⟨a, ⟨t, ht, ha⟩, hau⟩, huz⟩
        · rintro ⟨u, ⟨a, ⟨t, ht, ha⟩, hau⟩, huz⟩
          have h1 : u ∈ ⋃ r ∈ sum2 (v 2) (v 3), sum2 t r := by
            rw [← sum2_assoc]; exact Set.mem_biUnion ha hau
          rcases Set.mem_iUnion₂.mp h1 with ⟨r, hr, htr⟩
          have h2 : u ∈ ⋃ y ∈ sum2 (v 1) r, sum2 (v 0) y := by
            rw [← sum2_assoc]; exact Set.mem_biUnion ht htr
          rcases Set.mem_iUnion₂.mp h2 with ⟨y, hy, huy⟩
          have h3 : y ∈ ⋃ s ∈ sum2 (v 1) (v 2), sum2 s (v 3) := by
            rw [sum2_assoc]; exact Set.mem_biUnion hr hy
          rcases Set.mem_iUnion₂.mp h3 with ⟨s, hs, hsy⟩
          exact ⟨y, ⟨s, hs, hsy⟩, u, huy, huz⟩
      | ⟨2, _⟩ =>
        have hstep : NaryHyperop.nestAt hop ⟨2, by decide⟩ v =
            ⋃ y ∈ (⋃ s ∈ sum2 (v 2) (v 3), sum2 s (v 4)), ⋃ t ∈ sum2 (v 0) (v 1), sum2 t y := by
          ext z; simp only [NaryHyperop.mem_nestAt_iff, hop, NaryHyperop.slice_apply,
            NaryHyperop.splice_def, Set.mem_iUnion, exists_prop]; rfl
        rw [hstep]
        ext z
        simp only [fold5, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨y, ⟨s, hs, hsy⟩, t, ht, hty⟩
          have h1 : z ∈ ⋃ u ∈ sum2 t s, sum2 u (v 4) := by
            rw [sum2_assoc]; exact Set.mem_biUnion hsy hty
          rcases Set.mem_iUnion₂.mp h1 with ⟨u, hts, huz⟩
          have h2 : u ∈ ⋃ a ∈ sum2 t (v 2), sum2 a (v 3) := by
            rw [sum2_assoc]; exact Set.mem_biUnion hs hts
          rcases Set.mem_iUnion₂.mp h2 with ⟨a, ha, hau⟩
          exact ⟨u, ⟨a, ⟨t, ht, ha⟩, hau⟩, huz⟩
        · rintro ⟨u, ⟨a, ⟨t, ht, ha⟩, hau⟩, huz⟩
          have h1 : u ∈ ⋃ s ∈ sum2 (v 2) (v 3), sum2 t s := by
            rw [← sum2_assoc]; exact Set.mem_biUnion ha hau
          rcases Set.mem_iUnion₂.mp h1 with ⟨s, hs, hts⟩
          have h2 : z ∈ ⋃ y ∈ sum2 s (v 4), sum2 t y := by
            rw [← sum2_assoc]; exact Set.mem_biUnion hts huz
          rcases Set.mem_iUnion₂.mp h2 with ⟨y, hy, hty⟩
          exact ⟨y, ⟨s, hs, hy⟩, t, ht, hty⟩
    exact (hnest i).trans (hnest j).symm
  hadd_quasi a b i := by
    match i with
    | ⟨0, _⟩ =>
      obtain ⟨u, hu⟩ := sum2_total b (negOp (a 2))
      obtain ⟨x, hx⟩ := sum2_total u (negOp (a 1))
      refine ⟨x, ?_⟩
      exact Set.mem_biUnion ((sum2_rev x (a 1) u).mpr hx)
        ((sum2_rev u (a 2) b).mpr hu)
    | ⟨1, _⟩ =>
      obtain ⟨u, hu⟩ := sum2_total b (negOp (a 2))
      obtain ⟨x, hx⟩ := sum2_total u (negOp (a 0))
      refine ⟨x, ?_⟩
      have h0 : u ∈ sum2 (a 0) x := by
        rw [sum2_comm]; exact (sum2_rev x (a 0) u).mpr hx
      exact Set.mem_biUnion h0 ((sum2_rev u (a 2) b).mpr hu)
    | ⟨2, _⟩ =>
      obtain ⟨u, hu⟩ := sum2_total (a 0) (a 1)
      obtain ⟨x, hx⟩ := sum2_total b (negOp u)
      refine ⟨x, ?_⟩
      have h2 : b ∈ sum2 u x := by
        rw [sum2_comm]; exact (sum2_rev x u b).mpr hx
      exact Set.mem_biUnion hu h2
  two_le_m := by decide
  hadd_comm σ v := by
    dsimp only [Function.comp_apply]
    rcases fin3_perm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]
    · rw [h0, h1, h2]; exact hadd_perm_pair12 (v 0) (v 2) (v 1)
    · rw [h0, h1, h2]; exact hadd_perm_pair01 (v 1) (v 0) (v 2)
    · rw [h0, h1, h2, hadd_perm_pair12, hadd_perm_pair01]
    · rw [h0, h1, h2, hadd_perm_pair01, hadd_perm_pair12]
    · rw [h0, h1, h2, hadd_perm_pair01, hadd_perm_pair12, hadd_perm_pair01]
  zero_scalar i x := by
    change (⋃ u ∈ sum2 (constWith 3 Ex33.zero i x 0) (constWith 3 Ex33.zero i x 1),
      sum2 u (constWith 3 Ex33.zero i x 2)) = {x}
    match i with
    | ⟨0, _⟩ => simp [sum2_zero]
    | ⟨1, _⟩ => simp [zero_sum2, sum2_zero]
    | ⟨2, _⟩ => simp [zero_sum2]
  zero_mem_hadd_neg x := by
    change Ex33.zero ∈ ⋃ u ∈ sum2 (pairConst 3 x (negOp x) .zero 0)
        (pairConst 3 x (negOp x) .zero 1),
      sum2 u (pairConst 3 x (negOp x) .zero 2)
    cases x with
    | zero => exact Set.mem_biUnion rfl rfl
    | one => exact Set.mem_biUnion (show Ex33.zero ∈ sum2 .one .two from trivial) rfl
    | two => exact Set.mem_biUnion (show Ex33.zero ∈ sum2 .two .one from trivial) rfl
  neg_unique x y hy := by
    cases x <;> cases y <;> simp [pairConst_apply, negOp, sum2] at hy ⊢
  hadd_rev x v i hx := by
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
    match i with
    | ⟨0, _⟩ =>
      have h1 : u ∈ sum2 x (negOp (v 2)) := (sum2_rev u (v 2) x).mp hxu
      have h2 : v 0 ∈ sum2 u (negOp (v 1)) := (sum2_rev (v 0) (v 1) u).mp hu
      have h3 : v 0 ∈ ⋃ t ∈ sum2 x (negOp (v 1)), sum2 t (negOp (v 2)) := by
        rw [hadd_perm_pair12]; exact Set.mem_biUnion h1 h2
      simpa using h3
    | ⟨1, _⟩ =>
      have h1 : u ∈ sum2 x (negOp (v 2)) := (sum2_rev u (v 2) x).mp hxu
      have h2 : v 1 ∈ sum2 u (negOp (v 0)) := (sum2_rev (v 1) (v 0) u).mp (by rwa [sum2_comm])
      have h3 : v 1 ∈ ⋃ t ∈ sum2 (negOp (v 0)) x, sum2 t (negOp (v 2)) := by
        rw [hadd_perm_pair01, hadd_perm_pair12]; exact Set.mem_biUnion h1 h2
      simpa using h3
    | ⟨2, _⟩ =>
      have h1 : negOp u ∈ sum2 (negOp (v 0)) (negOp (v 1)) := (sum2_neg (v 0) (v 1) u).mpr hu
      have h2 : v 2 ∈ sum2 (negOp u) x := by
        rw [sum2_comm]; exact (sum2_rev (v 2) u x).mp (by rwa [sum2_comm])
      simpa using Set.mem_biUnion h1 h2

private lemma hadd_eq (v : Fin 3 → Ex33) :
    NaryHyperAdd.hadd v = ⋃ u ∈ sum2 (v 0) (v 1), sum2 u (v 2) := rfl

instance instCommNarySemigroup : CommNarySemigroup Ex33 3 where
  nmul x := mul2 (mul2 (x 0) (x 1)) (x 2)
  nmul_assoc i j v := by
    let nop : (Fin 3 → Ex33) → Ex33 := fun x ↦ mul2 (mul2 (x 0) (x 1)) (x 2)
    have hnest : ∀ k : Fin 3, NaryMulop.nestAt nop k v =
        mul2 (mul2 (mul2 (mul2 (v 0) (v 1)) (v 2)) (v 3)) (v 4) := fun k ↦ by
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [NaryMulop.nestAt_def, nop, NaryHyperop.splice_def,
          NaryHyperop.slice_apply, mul2_assoc]
    exact (hnest i).trans (hnest j).symm
  nmul_comm σ x := by
    dsimp only [Function.comp_apply]
    rcases fin3_perm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]
    · rw [h0, h1, h2, mul2_assoc, mul2_comm (x 2) (x 1), ← mul2_assoc]
    · rw [h0, h1, h2, mul2_comm (x 1) (x 0)]
    · rw [h0, h1, h2, mul2_comm, ← mul2_assoc]
    · rw [h0, h1, h2, mul2_assoc, mul2_comm]
    · rw [h0, h1, h2, mul2_comm (x 2) (x 1), mul2_comm, ← mul2_assoc]

private lemma nmul_eq (x : Fin 3 → Ex33) :
    NaryMul.nmul x = mul2 (mul2 (x 0) (x 1)) (x 2) := rfl

/-- **Erratum witness (Example `\ref{ex}`, line 225)**: `Ex33` fails distributivity of `nmul`
over `hadd` (`0 ∈ g(2, f(1, 1, 2), 1)`, whereas `f(g(2,1,1), g(2,1,1), g(2,2,1)) = {2}`). -/
theorem ex33_not_distributive :
    ¬ NaryMulop.IsDistributive (NaryMul.nmul (R := Ex33) (n := 3))
      (NaryHyperAdd.hadd (H := Ex33) (m := 3)) := by
  intro hdist
  have hd := hdist ![.two, .one, .one] 1 ![.one, .one, .two]
  have hmem : (Ex33.zero : Ex33) ∈ NaryMulop.nmulAt (NaryMul.nmul (R := Ex33) (n := 3))
      ![.two, .one, .one] 1 (NaryHyperAdd.hadd ![.one, .one, .two]) := by
    refine ⟨.zero, ?_, rfl⟩
    rw [hadd_eq]
    exact Set.mem_biUnion (show (Ex33.one : Ex33) ∈ sum2 .one .one from rfl)
      (show (Ex33.zero : Ex33) ∈ sum2 .one .two from trivial)
  rw [hd, hadd_eq] at hmem
  have h0 : NaryMul.nmul (Function.update ![Ex33.two, .one, .one] 1 .one) = .two := rfl
  have h2 : NaryMul.nmul (Function.update ![Ex33.two, .one, .one] 1 .two) = .two := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h2, sum2,
    Set.mem_iUnion, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨u, rfl, hzero⟩
  exact absurd hzero (by decide)

/-- **Erratum witness (Example `\ref{ex}`, line 232)**: `P = {0, 2}` is not a subhypergroup of
`(Ex33, hadd)`, because `0 ∈ hadd ![2, 2, x]` has no solution `x ∈ {0, 2}`. -/
theorem ex33_pair02_not_subhypergroup :
    ¬ NaryHyperop.IsSubhypergroup (NaryHyperAdd.hadd (H := Ex33) (m := 3))
      ({Ex33.zero, Ex33.two} : Set Ex33) := by
  rintro ⟨_, _, hquasi⟩
  rcases hquasi (fun _ ↦ .two) (fun _ ↦ .inr rfl) .zero (.inl rfl) 0 with ⟨x, hx, h0⟩
  rw [hadd_eq] at h0
  rcases hx with rfl | rfl <;>
    simp [sum2] at h0

/-- **Erratum witness (Example `\ref{ex}`, line 232)**: `{0, 2}` is not disjoint from
`S = {1, 2}`. -/
theorem ex33_pair02_not_disjoint :
    ¬ Disjoint ({Ex33.zero, Ex33.two} : Set Ex33) {Ex33.one, Ex33.two} := by
  intro hdisj
  exact Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem _ rfl) (Set.mem_insert_of_mem _ rfl)

end Ex33

/-- Corrected 3-element sign $(3,3)$-hyperfield (`{0, 1, -1}` encoded via `Ex33` addition and
sign multiplication `g(1, 2, 2) = 1`, `g(2, 2, 2) = 2`). -/
structure Sign33 where
  /-- Underlying element of `Ex33` (`zero = 0, one = 1, two = -1`). -/
  val : Ex33
  deriving DecidableEq

namespace Sign33

instance instOne : One Sign33 := ⟨⟨.one⟩⟩

/-- Binary multiplication on `Sign33` representing `{0, 1, -1}` under integer multiplication. -/
def mul (x y : Sign33) : Sign33 :=
  match x.val, y.val with
  | .zero, _ => ⟨.zero⟩
  | _, .zero => ⟨.zero⟩
  | .one, yv => ⟨yv⟩
  | xv, .one => ⟨xv⟩
  | .two, .two => ⟨.one⟩

private lemma mul_comm (x y : Sign33) : mul x y = mul y x := by
  rcases x with ⟨a⟩; rcases y with ⟨b⟩; cases a <;> cases b <;> rfl

private lemma mul_assoc (x y z : Sign33) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a⟩; rcases y with ⟨b⟩; rcases z with ⟨c⟩
  cases a <;> cases b <;> cases c <;> rfl

private lemma one_mul (x : Sign33) : mul 1 x = x := by
  rcases x with ⟨a⟩; cases a <;> rfl

private lemma mul_one (x : Sign33) : mul x 1 = x := by
  rcases x with ⟨a⟩; cases a <;> rfl

private lemma ext_val {x y : Sign33} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance instCanonicalNaryHypergroup : CanonicalNaryHypergroup Sign33 3 where
  zero := ⟨.zero⟩
  neg x := ⟨-x.val⟩
  hadd v := {z : Sign33 | z.val ∈ NaryHyperAdd.hadd (fun i ↦ (v i).val)}
  hadd_total v := by
    obtain ⟨z, hz⟩ := CanonicalNaryHypergroup.hadd_nonempty (fun i ↦ (v i).val)
    exact ⟨⟨z⟩, hz⟩
  hadd_assoc i j v := by
    ext z
    simp only [NaryHyperop.mem_nestAt_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hz⟩
      have hsp : z.val ∈ NaryHyperAdd.hadd (NaryHyperop.splice 3 i (fun t ↦ (v t).val) y.val) := by
        convert hz using 2; ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
      have hmem : z.val ∈ NaryHyperop.nestAt (NaryHyperAdd.hadd (H := Ex33)) i
          (fun t ↦ (v t).val) :=
        NaryHyperop.mem_nestAt_iff.mpr ⟨y.val, hy, hsp⟩
      rw [NarySemihypergroup.hadd_assoc (H := Ex33) i j] at hmem
      rcases NaryHyperop.mem_nestAt_iff.mp hmem with ⟨u, hu, hzu⟩
      refine ⟨⟨u⟩, hu, ?_⟩
      convert hzu using 2; ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
    · rintro ⟨y, hy, hz⟩
      have hsp : z.val ∈ NaryHyperAdd.hadd (NaryHyperop.splice 3 j (fun t ↦ (v t).val) y.val) := by
        convert hz using 2; ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
      have hmem : z.val ∈ NaryHyperop.nestAt (NaryHyperAdd.hadd (H := Ex33)) j
          (fun t ↦ (v t).val) :=
        NaryHyperop.mem_nestAt_iff.mpr ⟨y.val, hy, hsp⟩
      rw [← NarySemihypergroup.hadd_assoc (H := Ex33) i j] at hmem
      rcases NaryHyperop.mem_nestAt_iff.mp hmem with ⟨u, hu, hzu⟩
      refine ⟨⟨u⟩, hu, ?_⟩
      convert hzu using 2; ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
  hadd_quasi a b i := by
    obtain ⟨x, hx⟩ := NaryHypergroup.hadd_quasi (fun j ↦ (a j).val) b.val i
    refine ⟨⟨x⟩, ?_⟩
    change b.val ∈ NaryHyperAdd.hadd (fun j ↦ (Function.update a i ⟨x⟩ j).val)
    convert hx using 2; ext j; by_cases hj : j = i <;> simp [hj]
  two_le_m := by decide
  hadd_comm σ v := by
    ext z
    change z.val ∈ NaryHyperAdd.hadd (fun i ↦ ((v ∘ σ) i).val) ↔
      z.val ∈ NaryHyperAdd.hadd (fun i ↦ (v i).val)
    exact Set.ext_iff.mp (CanonicalNaryHypergroup.hadd_perm σ (fun i ↦ (v i).val)) z.val
  zero_scalar i x := by
    ext z
    change z.val ∈ NaryHyperAdd.hadd (fun j ↦ (constWith 3 (⟨.zero⟩ : Sign33) i x j).val) ↔
      z ∈ ({x} : Set Sign33)
    have hcw : (fun j ↦ (constWith 3 (⟨.zero⟩ : Sign33) i x j).val) =
        constWith 3 (0 : Ex33) i x.val := by
      ext j; by_cases hj : j = i <;> simp [hj]; rfl
    rw [hcw, CanonicalNaryHypergroup.hadd_constWith_zero, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact ⟨ext_val, congrArg Sign33.val⟩
  zero_mem_hadd_neg x := by
    change (0 : Ex33) ∈ NaryHyperAdd.hadd
      (fun j ↦ (pairConst 3 x ⟨-x.val⟩ ⟨.zero⟩ j).val)
    have hpc : (fun j ↦ (pairConst 3 x ⟨-x.val⟩ ⟨.zero⟩ j).val) =
        pairConst 3 x.val (-x.val) 0 := by
      ext j; simp only [pairConst_apply]; split_ifs <;> rfl
    rw [hpc]
    exact CanonicalNaryHypergroup.zero_mem_hadd_neg x.val
  neg_unique x y hy := by
    have hy' : (0 : Ex33) ∈ NaryHyperAdd.hadd
        (fun j ↦ (pairConst 3 x y ⟨.zero⟩ j).val) := hy
    have hpc : (fun j ↦ (pairConst 3 x y ⟨.zero⟩ j).val) =
        pairConst 3 x.val y.val 0 := by
      ext j; simp only [pairConst_apply]; split_ifs <;> rfl
    rw [hpc] at hy'
    exact ext_val (CanonicalNaryHypergroup.neg_unique x.val y.val hy')
  hadd_rev x v i hx := by
    have hx' : x.val ∈ NaryHyperAdd.hadd (fun k ↦ (v k).val) := hx
    change (v i).val ∈ NaryHyperAdd.hadd
      (fun j ↦ (Function.update (fun k ↦ (⟨-(v k).val⟩ : Sign33)) i x j).val)
    have hupd : (fun j ↦ (Function.update (fun k ↦ (⟨-(v k).val⟩ : Sign33)) i x j).val) =
        Function.update (fun k ↦ -(v k).val) i x.val := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd]
    exact CanonicalNaryHypergroup.hadd_rev x.val (fun k ↦ (v k).val) i hx'

instance instCommNarySemigroup : CommNarySemigroup Sign33 3 where
  nmul x := mul (mul (x 0) (x 1)) (x 2)
  nmul_assoc i j v := by
    let nop : (Fin 3 → Sign33) → Sign33 := fun x ↦ mul (mul (x 0) (x 1)) (x 2)
    have hnest : ∀ k : Fin 3, NaryMulop.nestAt nop k v =
        mul (mul (mul (mul (v 0) (v 1)) (v 2)) (v 3)) (v 4) := fun k ↦ by
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [NaryMulop.nestAt_def, nop, NaryHyperop.splice_def,
          NaryHyperop.slice_apply, mul_assoc]
    exact (hnest i).trans (hnest j).symm
  nmul_comm σ x := by
    dsimp only [Function.comp_apply]
    rcases Ex33.fin3_perm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]
    · rw [h0, h1, h2, mul_assoc, mul_comm (x 2) (x 1), ← mul_assoc]
    · rw [h0, h1, h2, mul_comm (x 1) (x 0)]
    · rw [h0, h1, h2, mul_comm, ← mul_assoc]
    · rw [h0, h1, h2, mul_assoc, mul_comm]
    · rw [h0, h1, h2, mul_comm (x 2) (x 1), mul_comm, ← mul_assoc]

private lemma nmul_eq_fold (x : Fin 3 → Sign33) :
    NaryMul.nmul x = mul (mul (x 0) (x 1)) (x 2) := rfl

private lemma nmul_update_eq (a : Fin 3 → Sign33) (i : Fin 3) (y : Sign33) :
    NaryMul.nmul (Function.update a i y) =
      mul (match i with
        | ⟨0, _⟩ => mul (a 1) (a 2)
        | ⟨1, _⟩ => mul (a 0) (a 2)
        | ⟨2, _⟩ => mul (a 0) (a 1)) y := by
  match i with
  | ⟨0, _⟩ =>
    change mul (mul y (a 1)) (a 2) = mul (mul (a 1) (a 2)) y
    rw [mul_assoc, mul_comm]
  | ⟨1, _⟩ =>
    change mul (mul (a 0) y) (a 2) = mul (mul (a 0) (a 2)) y
    rw [mul_comm (a 0) y, mul_assoc, mul_comm]
  | ⟨2, _⟩ => rfl

private lemma mul_two_eq_neg (z : Sign33) : mul ⟨.two⟩ z = -z := by
  rcases z with ⟨a⟩; cases a <;> rfl

private lemma mul_zero_eq (z : Sign33) : mul ⟨.zero⟩ z = 0 := by
  rcases z with ⟨a⟩; cases a <;> rfl

instance instUnitalCommKrasnerMNHyperring : UnitalCommKrasnerMNHyperring Sign33 3 3 where
  one_le_n := by decide
  two_le_n := by decide
  nmul_hadd a i x := by
    let p : Sign33 := match i with
      | ⟨0, _⟩ => mul (a 1) (a 2)
      | ⟨1, _⟩ => mul (a 0) (a 2)
      | ⟨2, _⟩ => mul (a 0) (a 1)
    have hfun : (fun j : Fin 3 ↦ NaryMul.nmul (Function.update a i (x j))) =
        fun j ↦ mul p (x j) := funext fun j ↦ nmul_update_eq a i (x j)
    have hat : NaryMulop.nmulAt (NaryMul.nmul (R := Sign33)) a i (NaryHyperAdd.hadd x) =
        (mul p) '' NaryHyperAdd.hadd x := by
      ext z; simp only [NaryMulop.mem_nmulAt_iff, Set.mem_image]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, by rwa [← nmul_update_eq a i y]⟩,
        fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, by rwa [nmul_update_eq a i y]⟩⟩
    rw [hat, hfun]
    rcases hp : p with ⟨pv⟩
    cases pv with
    | zero =>
      have hz1 : (fun j : Fin 3 ↦ mul ⟨.zero⟩ (x j)) = fun _ ↦ (0 : Sign33) :=
        funext fun j ↦ mul_zero_eq (x j)
      rw [hz1, CanonicalNaryHypergroup.hadd_zero_const]
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, _, hyz⟩; rw [mul_zero_eq] at hyz; exact hyz.symm
      · rintro rfl
        obtain ⟨y, hy⟩ := CanonicalNaryHypergroup.hadd_nonempty x
        exact ⟨y, hy, mul_zero_eq y⟩
    | one =>
      have hone : (⟨.one⟩ : Sign33) = 1 := rfl
      have ho1 : (fun j : Fin 3 ↦ mul ⟨.one⟩ (x j)) = x :=
        funext fun j ↦ hone ▸ one_mul (x j)
      rw [ho1]
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by rw [hone, one_mul] at hyz; exact hyz ▸ hy,
        fun hz ↦ ⟨z, hz, hone ▸ one_mul z⟩⟩
    | two =>
      have ht1 : (fun j : Fin 3 ↦ mul ⟨.two⟩ (x j)) = fun j ↦ -(x j) :=
        funext fun j ↦ mul_two_eq_neg (x j)
      rw [ht1, ← CanonicalNaryHypergroup.image_neg_hadd]
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, (mul_two_eq_neg y).symm.trans hyz⟩,
        fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, (mul_two_eq_neg y).trans hyz⟩⟩
  zero_nmul x i := by
    rw [nmul_update_eq]
    generalize (match i with
      | ⟨0, _⟩ => mul (x 1) (x 2)
      | ⟨1, _⟩ => mul (x 0) (x 2)
      | ⟨2, _⟩ => mul (x 0) (x 1)) = m
    rcases m with ⟨mv⟩
    cases mv <;> rfl
  nmul_one i x := by
    match i with
    | ⟨0, _⟩ =>
      have h : NaryMul.nmul (constWith 3 (1 : Sign33) ⟨0, by decide⟩ x) =
          mul (mul x 1) 1 := rfl
      rw [h, mul_one, mul_one]
    | ⟨1, _⟩ =>
      have h : NaryMul.nmul (constWith 3 (1 : Sign33) ⟨1, by decide⟩ x) =
          mul (mul 1 x) 1 := rfl
      rw [h, one_mul, mul_one]
    | ⟨2, _⟩ =>
      have h : NaryMul.nmul (constWith 3 (1 : Sign33) ⟨2, by decide⟩ x) =
          mul (mul 1 1) x := rfl
      rw [h, one_mul, one_mul]

/-- The nonzero subset `S = {1, -1}` of `Sign33` is 3-ary multiplicative. -/
theorem sign33_S_isNaryMultiplicative :
    IsNaryMultiplicative 3 ({⟨.one⟩, ⟨.two⟩} : Set Sign33) := by
  refine ⟨⟨⟨.one⟩, .inl rfl⟩, fun x hx ↦ ?_⟩
  have hmul : ∀ a b : Sign33, a ∈ ({⟨.one⟩, ⟨.two⟩} : Set Sign33) →
      b ∈ ({⟨.one⟩, ⟨.two⟩} : Set Sign33) → mul a b ∈ ({⟨.one⟩, ⟨.two⟩} : Set Sign33) := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  rw [nmul_eq_fold]
  exact hmul _ _ (hmul _ _ (hx 0) (hx 1)) (hx 2)

private lemma mul_eq_zero_iff (a b : Sign33) : mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  rcases a with ⟨av⟩; rcases b with ⟨bv⟩
  cases av <;> cases bv <;> decide

/-- In the corrected sign hyperfield `Sign33`, `⊥ = {0}` is 3-ary `{1, 2}`-prime. -/
theorem sign33_bot_isNarySPrime :
    IsNarySPrime ({⟨.one⟩, ⟨.two⟩} : Set Sign33) (⊥ : MNHyperideal Sign33 3 3) := by
  refine ⟨?_, ⟨.one⟩, .inl rfl, fun x hx ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro y hy (rfl | rfl) <;> rw [SetLike.mem_coe, MNHyperideal.mem_bot] at hy <;>
      exact absurd hy (by decide)
  · rw [MNHyperideal.mem_bot, nmul_eq_fold, mul_eq_zero_iff, mul_eq_zero_iff] at hx
    have h0 : ∃ i : Fin 3, x i = 0 := by
      rcases hx with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases h0 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hi, UnitalCommKrasnerMNHyperring.binMul_zero (m := 3)]
    exact MNHyperideal.zero_mem _

/-- In the corrected sign hyperfield `Sign33`, `⊥ = {0}` is 3-ary `{1, 2}`-primary. -/
theorem sign33_bot_isNarySPrimary :
    IsNarySPrimary ({⟨.one⟩, ⟨.two⟩} : Set Sign33) (⊥ : MNHyperideal Sign33 3 3) :=
  sign33_bot_isNarySPrime.isNarySPrimary

end Sign33

/-! ### Section 2: Example 2 (`Ex24`, Non-Unital Krasner $(2,4)$-Hyperring) -/

/-- Four-element carrier `{0, 1, 2, 3}` from Example 2 (`main.tex` line 235). -/
inductive Ex24
  | zero : Ex24
  | one : Ex24
  | two : Ex24
  | three : Ex24
  deriving DecidableEq

namespace Ex24

/-- High bit distinguishing `{0, 1}` (`false`) from `{2, 3}` (`true`). -/
def bit1 : Ex24 → Bool
  | .zero | .one => false
  | .two | .three => true

/-- Low bit distinguishing `{0, 2}` (`false`) from `{1, 3}` (`true`). -/
def bit0 : Ex24 → Bool
  | .zero | .two => false
  | .one | .three => true

/-- Two-element Krasner hyperaddition on `Bool` (`1 + 1 = {0, 1}`). -/
def k2Add : Bool → Bool → Set Bool
  | false, y => {y}
  | x, false => {x}
  | true, true => Set.univ

private lemma k2Add_total (a b : Bool) : (k2Add a b).Nonempty := by
  cases a <;> cases b
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, trivial⟩

private lemma k2Add_comm (a b : Bool) : k2Add a b = k2Add b a := by
  cases a <;> cases b <;> rfl

private lemma k2Add_assoc (a b c : Bool) :
    (⋃ u ∈ k2Add a b, k2Add u c) = ⋃ v ∈ k2Add b c, k2Add a v := by
  ext z; cases a <;> cases b <;> cases c <;> cases z <;> simp [k2Add]

private def ofBits (b1 b0 : Bool) : Ex24 :=
  match b1, b0 with
  | false, false => .zero
  | false, true => .one
  | true, false => .two
  | true, true => .three

private lemma bit1_ofBits (b1 b0 : Bool) : bit1 (ofBits b1 b0) = b1 := by
  cases b1 <;> cases b0 <;> rfl

private lemma bit0_ofBits (b1 b0 : Bool) : bit0 (ofBits b1 b0) = b0 := by
  cases b1 <;> cases b0 <;> rfl

instance instCanonicalNaryHypergroup : CanonicalNaryHypergroup Ex24 2 where
  zero := .zero
  neg := id
  hadd v := {z : Ex24 | bit1 z = xor (bit1 (v 0)) (bit1 (v 1)) ∧
    bit0 z ∈ k2Add (bit0 (v 0)) (bit0 (v 1))}
  hadd_total v := by
    obtain ⟨c, hc⟩ := k2Add_total (bit0 (v 0)) (bit0 (v 1))
    exact ⟨ofBits (xor (bit1 (v 0)) (bit1 (v 1))) c, bit1_ofBits _ _, (bit0_ofBits _ _).symm ▸ hc⟩
  hadd_assoc i j v := by
    let hop : (Fin 2 → Ex24) → Set Ex24 := fun w ↦
      {z : Ex24 | bit1 z = xor (bit1 (w 0)) (bit1 (w 1)) ∧
        bit0 z ∈ k2Add (bit0 (w 0)) (bit0 (w 1))}
    have hnest : ∀ k : Fin 2, NaryHyperop.nestAt hop k v =
        {z : Ex24 | bit1 z = xor (xor (bit1 (v 0)) (bit1 (v 1))) (bit1 (v 2)) ∧
          bit0 z ∈ ⋃ u ∈ k2Add (bit0 (v 0)) (bit0 (v 1)), k2Add u (bit0 (v 2))} := fun k ↦ by
      ext z
      simp only [NaryHyperop.mem_nestAt_iff, Set.mem_ofPred_eq, hop]
      match k with
      | ⟨0, _⟩ =>
        constructor
        · rintro ⟨y, ⟨hy1, hy0⟩, ⟨hz1, hz0⟩⟩
          exact ⟨by simpa [NaryHyperop.splice_def, NaryHyperop.slice_apply, hy1] using hz1,
            Set.mem_biUnion hy0 (by simpa [NaryHyperop.splice_def] using hz0)⟩
        · rintro ⟨hz1, hz0⟩
          rcases Set.mem_iUnion₂.mp hz0 with ⟨u, hu, hzu⟩
          let y := ofBits (xor (bit1 (v 0)) (bit1 (v 1))) u
          exact ⟨y, ⟨bit1_ofBits _ _, (bit0_ofBits _ _).symm ▸ hu⟩,
            ⟨by simpa [NaryHyperop.splice_def, y, bit1_ofBits] using hz1,
             by simpa [NaryHyperop.splice_def, y, bit0_ofBits] using hzu⟩⟩
      | ⟨1, _⟩ =>
        rw [k2Add_assoc]
        constructor
        · rintro ⟨y, ⟨hy1, hy0⟩, ⟨hz1, hz0⟩⟩
          exact ⟨by simpa [NaryHyperop.splice_def, NaryHyperop.slice_apply, hy1,
              Bool.xor_assoc] using hz1,
            Set.mem_biUnion hy0 (by simpa [NaryHyperop.splice_def] using hz0)⟩
        · rintro ⟨hz1, hz0⟩
          rcases Set.mem_iUnion₂.mp hz0 with ⟨u, hu, hzu⟩
          let y := ofBits (xor (bit1 (v 1)) (bit1 (v 2))) u
          exact ⟨y, ⟨bit1_ofBits _ _, (bit0_ofBits _ _).symm ▸ hu⟩,
            ⟨by simpa [NaryHyperop.splice_def, y, bit1_ofBits, Bool.xor_assoc] using hz1,
             by simpa [NaryHyperop.splice_def, y, bit0_ofBits] using hzu⟩⟩
    exact (hnest i).trans (hnest j).symm
  hadd_quasi a b i := by
    match i with
    | ⟨0, _⟩ =>
      have hk0 : ∃ c, bit0 b ∈ k2Add c (bit0 (a 1)) := by
        cases bit0 b <;> cases bit0 (a 1) <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩ |
          exact ⟨true, trivial⟩
      rcases hk0 with ⟨c, hc⟩
      refine ⟨ofBits (xor (bit1 b) (bit1 (a 1))) c, ?_, ?_⟩
      · simp [bit1_ofBits]
      · simpa [bit0_ofBits] using hc
    | ⟨1, _⟩ =>
      have hk0 : ∃ c, bit0 b ∈ k2Add (bit0 (a 0)) c := by
        cases bit0 (a 0) <;> cases bit0 b <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩ |
          exact ⟨true, trivial⟩
      rcases hk0 with ⟨c, hc⟩
      refine ⟨ofBits (xor (bit1 (a 0)) (bit1 b)) c, ?_, ?_⟩
      · simp [bit1_ofBits]
      · simpa [bit0_ofBits] using hc
  two_le_m := by decide
  hadd_comm σ v := by
    ext z
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    have hperm : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      rcases h0 : σ 0 with ⟨a, ha⟩; rcases h1 : σ 1 with ⟨b, hb⟩
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have : a ≠ b := fun h ↦ hne (by rw [h0, h1]; exact Fin.ext h)
      omega
    rcases hperm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1]
    · simp [h0, h1, Bool.xor_comm, k2Add_comm]
  zero_scalar i x := by
    ext z
    change (bit1 z = xor (bit1 (constWith 2 Ex24.zero i x 0))
        (bit1 (constWith 2 Ex24.zero i x 1)) ∧
      bit0 z ∈ k2Add (bit0 (constWith 2 Ex24.zero i x 0))
        (bit0 (constWith 2 Ex24.zero i x 1))) ↔ z ∈ ({x} : Set Ex24)
    simp only [Set.mem_singleton_iff]
    match i with
    | ⟨0, _⟩ =>
      simp only [constWith_apply]
      cases x <;> cases z <;> simp [bit1, bit0, k2Add]
    | ⟨1, _⟩ =>
      simp only [constWith_apply]
      cases x <;> cases z <;> simp [bit1, bit0, k2Add]
  zero_mem_hadd_neg x := by
    cases x <;> simp [bit1, bit0, k2Add, pairConst_apply]
  neg_unique x y hy := by
    cases x <;> cases y <;> simp [bit1, bit0, k2Add, pairConst_apply] at hy ⊢
  hadd_rev x v i hx := by
    rcases hx with ⟨hx1, hx0⟩
    match i with
    | ⟨0, _⟩ =>
      have h1 : bit1 (v 0) = xor (bit1 x) (bit1 (v 1)) := by
        rw [hx1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      have h0 : bit0 (v 0) ∈ k2Add (bit0 x) (bit0 (v 1)) := by
        cases hb0 : bit0 (v 0) <;> cases hb1 : bit0 (v 1) <;> cases hbx : bit0 x <;>
          simp [hb0, hb1, hbx, k2Add] at hx0 ⊢
      simpa using ⟨h1, h0⟩
    | ⟨1, _⟩ =>
      have h1 : bit1 (v 1) = xor (bit1 (v 0)) (bit1 x) := by
        rw [hx1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      have h0 : bit0 (v 1) ∈ k2Add (bit0 (v 0)) (bit0 x) := by
        cases hb0 : bit0 (v 0) <;> cases hb1 : bit0 (v 1) <;> cases hbx : bit0 x <;>
          simp [hb0, hb1, hbx, k2Add] at hx0 ⊢
      simpa using ⟨h1, h0⟩

private lemma mem_hadd_iff (v : Fin 2 → Ex24) (z : Ex24) :
    z ∈ NaryHyperAdd.hadd v ↔
      bit1 z = xor (bit1 (v 0)) (bit1 (v 1)) ∧ bit0 z ∈ k2Add (bit0 (v 0)) (bit0 (v 1)) :=
  Iff.rfl

/-- 4-ary multiplication on `Ex24`: returns `.two` when all four arguments lie in `{2, 3}`,
and `.zero` otherwise (`main.tex` line 249). -/
def mulOp (x : Fin 4 → Ex24) : Ex24 :=
  if ∀ i : Fin 4, bit1 (x i) = true then .two else .zero

private lemma mulOp_nestAt (k : Fin 4) (v : Fin 7 → Ex24) :
    NaryMulop.nestAt mulOp k v =
      if ∀ u : Fin 7, bit1 (v u) = true then .two else .zero := by
  simp only [NaryMulop.nestAt_def, mulOp]
  have hcheck : (∀ s : Fin 4, bit1 (NaryHyperop.slice 4 k v s) = true) ∧
      (∀ t : Fin 4, t ≠ k → bit1 (NaryHyperop.splice 4 k v .zero t) = true) ↔
      ∀ u : Fin 7, bit1 (v u) = true := by
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [NaryHyperop.slice_apply, NaryHyperop.splice_def]
      constructor
      · rintro ⟨hs, ht⟩ u
        match u with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
          first | exact hs 0 | exact hs 1 | exact hs 2 | exact hs 3 |
            exact ht 0 (by intro h; cases h) | exact ht 1 (by intro h; cases h) |
            exact ht 2 (by intro h; cases h) | exact ht 3 (by intro h; cases h)
      · intro hu
        refine ⟨fun s ↦ hu _, fun t htk ↦ ?_⟩
        split_ifs
        · exact hu _
        · exact absurd (Fin.ext (by assumption)) htk
        · exact hu _
  by_cases hall : ∀ u : Fin 7, bit1 (v u) = true
  · have ⟨hs, ht⟩ := hcheck.mpr hall
    simp only [hall, hs]
    have hsp : ∀ t : Fin 4, bit1 (NaryHyperop.splice 4 k v .two t) = true := fun t ↦ by
      by_cases htk : t = k
      · subst htk; simp [bit1]
      · simpa [NaryHyperop.splice_def, Fin.val_ne_of_ne htk] using ht t htk
    simp [hsp]
  · simp only [hall, ↓reduceIte]
    by_cases hs : ∀ s : Fin 4, bit1 (NaryHyperop.slice 4 k v s) = true
    · simp only [hs]
      have hnt : ¬∀ t : Fin 4, bit1 (NaryHyperop.splice 4 k v .two t) = true := by
        intro hsp; apply hall; apply hcheck.mp
        exact ⟨hs, fun t htk ↦ by
          have := hsp t
          simpa [NaryHyperop.splice_def, Fin.val_ne_of_ne htk] using this⟩
      simp [hnt]
    · simp only [hs, ↓reduceIte]
      have hnt : ¬∀ t : Fin 4, bit1 (NaryHyperop.splice 4 k v .zero t) = true := fun hsp ↦ by
        have := hsp k; simp [bit1] at this
      simp [hnt]

instance instCommNarySemigroup : CommNarySemigroup Ex24 4 where
  nmul := mulOp
  nmul_assoc i j v := by rw [mulOp_nestAt, mulOp_nestAt]
  nmul_comm σ x := by
    simp only [mulOp, Function.comp_apply]
    have heq : (∀ i, bit1 (x (σ i)) = true) ↔ ∀ i, bit1 (x i) = true :=
      ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    exact if_congr heq rfl rfl

private lemma nmul_eq (x : Fin 4 → Ex24) :
    NaryMul.nmul x = if ∀ i : Fin 4, bit1 (x i) = true then .two else .zero := rfl

instance instCommKrasnerMNHyperring : CommKrasnerMNHyperring Ex24 2 4 where
  one_le_n := by decide
  nmul_hadd a i x := by
    by_cases hfixed : ∀ j : Fin 4, j ≠ i → bit1 (a j) = true
    · have hat : NaryMulop.nmulAt (NaryMul.nmul (R := Ex24)) a i (NaryHyperAdd.hadd x) =
          {z : Ex24 | ∃ y ∈ NaryHyperAdd.hadd x,
            z = if bit1 y = true then .two else .zero} := by
        ext z; simp only [NaryMulop.mem_nmulAt_iff, Set.mem_ofPred_eq]
        refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
        rw [nmul_eq]
        have hiff : (∀ j : Fin 4, bit1 (Function.update a i y j) = true) ↔ bit1 y = true := by
          refine ⟨fun h ↦ by simpa using h i, fun hy j ↦ ?_⟩
          by_cases hji : j = i
          · subst hji; simpa using hy
          · simpa [hji] using hfixed j hji
        rw [if_congr hiff rfl rfl, eq_comm]
      have hvals : (fun j : Fin 2 ↦ NaryMul.nmul (Function.update a i (x j))) =
          fun j ↦ if bit1 (x j) = true then .two else .zero := by
        ext j; rw [nmul_eq]
        have hiff : (∀ k : Fin 4, bit1 (Function.update a i (x j) k) = true) ↔
            bit1 (x j) = true := by
          refine ⟨fun h ↦ by simpa using h i, fun hj k ↦ ?_⟩
          by_cases hki : k = i
          · subst hki; simpa using hj
          · simpa [hki] using hfixed k hki
        exact if_congr hiff rfl rfl
      rw [hat, hvals]
      ext z
      simp only [Set.mem_ofPred_eq, mem_hadd_iff]
      have hleft : (∃ y : Ex24, (bit1 y = xor (bit1 (x 0)) (bit1 (x 1)) ∧
          bit0 y ∈ k2Add (bit0 (x 0)) (bit0 (x 1))) ∧
          z = if bit1 y = true then .two else .zero) ↔
          z = if xor (bit1 (x 0)) (bit1 (x 1)) = true then .two else .zero := by
        constructor
        · rintro ⟨y, ⟨hy1, _⟩, rfl⟩; rw [hy1]
        · rintro rfl
          obtain ⟨c, hc⟩ := k2Add_total (bit0 (x 0)) (bit0 (x 1))
          exact ⟨ofBits (xor (bit1 (x 0)) (bit1 (x 1))) c,
            ⟨bit1_ofBits _ _, (bit0_ofBits _ _).symm ▸ hc⟩, by rw [bit1_ofBits]⟩
      rw [hleft]
      cases bit1 (x 0) <;> cases bit1 (x 1) <;> cases z <;> simp [bit1, bit0, k2Add]
    · have hnot : ∃ j : Fin 4, j ≠ i ∧ bit1 (a j) ≠ true := by
        push Not at hfixed; exact hfixed
      rcases hnot with ⟨j, hji, hj⟩
      have hzero : ∀ y : Ex24, NaryMul.nmul (Function.update a i y) = .zero := fun y ↦ by
        rw [nmul_eq]; simp only [ite_eq_right_iff]; intro h
        exact absurd (by simpa [hji] using h j) hj
      have hfun : (fun k : Fin 2 ↦ NaryMul.nmul (Function.update a i (x k))) = fun _ ↦ .zero :=
        funext fun k ↦ hzero (x k)
      rw [hfun]
      ext z; simp only [NaryMulop.mem_nmulAt_iff, mem_hadd_iff]
      constructor
      · rintro ⟨y, _, rfl⟩; rw [hzero]; simp [bit1, bit0, k2Add]
      · rintro ⟨hz1, hz0⟩
        obtain ⟨y, hy⟩ := CanonicalNaryHypergroup.hadd_nonempty x
        refine ⟨y, hy, ?_⟩
        rw [hzero]
        have hz0' : z = .zero := by
          cases z <;> simp [bit1, bit0, k2Add] at hz1 hz0 ⊢
        exact hz0'.symm
  zero_nmul x i := by
    rw [nmul_eq]
    change (if ∀ j : Fin 4, bit1 (Function.update x i .zero j) = true then Ex24.two else .zero) =
      .zero
    simp only [ite_eq_right_iff]
    intro h; have := h i; simp [bit1] at this

/-- The zero hyperideal `{0}` of the non-unital Krasner $(2,4)$-hyperring `Ex24`. -/
def zeroIdeal : MNHyperideal Ex24 2 4 :=
  MNHyperideal.ofZeroNegBinHadd {(0 : Ex24)} rfl
    (fun _ hx ↦ by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]; rfl)
    (fun _ _ hx hy ↦ by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy, NaryHyperAdd.zero_binHadd])
    (fun x i hx ↦ by
      rw [Set.mem_singleton_iff] at hx ⊢
      have hupd : Function.update x i 0 = x := by
        ext j; by_cases hj : j = i
        · subst hj; simp [hx]
        · simp [hj]
      rw [← hupd, KrasnerMNHyperring.nmul_update_zero (m := 2)])

/-- `S = {2, 3}` is a 4-ary multiplicative subset of `Ex24`. -/
theorem ex24_S_isNaryMultiplicative :
    IsNaryMultiplicative 4 ({Ex24.two, Ex24.three} : Set Ex24) := by
  refine ⟨⟨.two, .inl rfl⟩, fun x hx ↦ ?_⟩
  have hb : ∀ i : Fin 4, bit1 (x i) = true := fun i ↦ by
    rcases hx i with h2 | h3
    · rw [h2]; rfl
    · rw [Set.mem_singleton_iff] at h3; rw [h3]; rfl
  rw [nmul_eq]
  simp [hb]

/-- In `Ex24`, `zeroIdeal = {0}` is not 4-ary prime (`nmul ![1, 2, 2, 3] = 0`, while
`1, 2, 3 ∉ zeroIdeal`). -/
theorem ex24_zeroIdeal_not_prime :
    ∃ x : Fin 4 → Ex24, NaryMul.nmul x ∈ zeroIdeal ∧ ∀ i : Fin 4, x i ∉ zeroIdeal := by
  refine ⟨![.one, .two, .two, .three], ?_, fun i ↦ ?_⟩
  · change NaryMul.nmul ![Ex24.one, .two, .two, .three] = .zero
    rw [nmul_eq]
    have hnot : ¬∀ i : Fin 4, bit1 (![Ex24.one, .two, .two, .three] i) = true := by
      intro h; have := h 0; simp [bit1] at this
    simp [hnot]
  · change ![Ex24.one, .two, .two, .three] i ≠ .zero
    decide +revert

/-- **Erratum witness (Example 2, line 250)**: `Ex24` has no multiplicative scalar identity `1`,
whereas Definition line 223 invokes `g(s, x_i, 1^{(n-2)})`. -/
theorem ex24_no_one : ¬ ∃ e : Ex24, NaryMulop.IsOne (NaryMul.nmul (R := Ex24) (n := 4)) e := by
  rintro ⟨e, he⟩
  have h1 := he 0 .one
  rw [nmul_eq] at h1
  split_ifs at h1

end Ex24

/-! ### Section 3: Unital Separating and Joint-Satisfiability Witnesses on `DiscreteHyper ℤ` -/

section DiscreteZ23

private lemma int23_mem_span_iff {k : ℤ} {x : DiscreteHyper ℤ} :
    x ∈ MNHyperideal.span (m := 2) (n := 3) ({(⟨k⟩ : DiscreteHyper ℤ)}) ↔
      k ∣ x.val := by
  rw [MNHyperideal.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨⟨q⟩, ?_⟩⟩
  · have h := congrArg DiscreteHyper.val hr
    rw [DiscreteHyper.val_binMul (n := 3)] at h
    exact h.symm.trans (mul_comm _ _)
  · ext
    rw [DiscreteHyper.val_binMul (n := 3)]
    exact (mul_comm _ _).trans hq.symm

private lemma int_dvd_six_of_dvd_two_three {a : ℤ} (h2 : (2 : ℤ) ∣ a) (h3 : (3 : ℤ) ∣ a) :
    (6 : ℤ) ∣ a := by
  rcases h2 with ⟨q, rfl⟩
  rcases h3 with ⟨r, hr⟩
  exact ⟨q - r, by omega⟩

private lemma int_dvd_twelve_of_dvd_four_three {a : ℤ} (h4 : (4 : ℤ) ∣ a) (h3 : (3 : ℤ) ∣ a) :
    (12 : ℤ) ∣ a := by
  rcases h4 with ⟨q, rfl⟩
  rcases h3 with ⟨r, hr⟩
  exact ⟨r - q, by omega⟩

/-- The hyperideal `⟨6⟩` in `DiscreteHyper ℤ` at `(2,3)` is `S`-prime for `S = {2^k}` but not
3-ary prime. -/
theorem int23_span6_isNarySPrime_not_isNaryPrime :
    let I : MNHyperideal (DiscreteHyper ℤ) 2 3 := MNHyperideal.span (m := 2) (n := 3) {⟨6⟩}
    let S : Set (DiscreteHyper ℤ) := {x | ∃ k : ℕ, x.val = (2 : ℤ) ^ k}
    IsNaryMultiplicative 3 S ∧ (1 : DiscreteHyper ℤ) ∈ S ∧
      IsNarySPrime S I ∧ ¬ IsNaryPrime I := by
  intro I S
  have hS : IsNaryMultiplicative 3 S := by
    refine ⟨⟨1, ⟨0, rfl⟩⟩, fun x hx ↦ ?_⟩
    choose k hk using hx
    refine ⟨k 0 + k 1 + k 2, ?_⟩
    rw [DiscreteHyper.val_nmul, Fin.prod_univ_three, hk 0, hk 1, hk 2, pow_add, pow_add]
  have h1S : (1 : DiscreteHyper ℤ) ∈ S := ⟨0, rfl⟩
  have hdisj : Disjoint (I : Set (DiscreteHyper ℤ)) S := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨k, hxk⟩
    rw [SetLike.mem_coe, int23_mem_span_iff, hxk] at hxI
    have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ k := dvd_trans ⟨2, by decide⟩ hxI
    have h32 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow h3
    exact absurd h32 (by decide)
  have hSprime : IsNarySPrime S I := by
    refine (isNarySPrime_iff_binMul hS).mpr ⟨hdisj, ⟨2⟩, ⟨1, rfl⟩, fun a b hab ↦ ?_⟩
    rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)] at hab
    have h3 : (3 : ℤ) ∣ a.val * b.val := dvd_trans ⟨2, by decide⟩ hab
    rcases Int.prime_three.dvd_or_dvd h3 with ha | hb
    · left
      rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)]
      rcases ha with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
    · right
      rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)]
      rcases hb with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
  have hnotprime : ¬ IsNaryPrime I := by
    intro hp
    have hnm : NaryMul.nmul ![⟨2⟩, ⟨3⟩, (1 : DiscreteHyper ℤ)] ∈ I := by
      rw [int23_mem_span_iff, DiscreteHyper.val_nmul, Fin.prod_univ_three]
      norm_num
    rcases hp.nmul_mem hnm with ⟨i, hi⟩
    rw [int23_mem_span_iff] at hi
    exact absurd hi (by decide +revert)
  exact ⟨hS, h1S, hSprime, hnotprime⟩

/-- Radical of `⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)` is `⟨6⟩`. -/
theorem int23_span12_radical_eq_span6 :
    hyperidealRadical (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) =
      MNHyperideal.span (m := 2) (n := 3) {⟨6⟩} := by
  ext z
  rw [mem_hyperidealRadical_iff_exists_binPow, int23_mem_span_iff]
  refine ⟨fun ⟨k, _, hpow⟩ ↦ ?_, fun h6 ↦ ⟨2, by decide, ?_⟩⟩
  · rw [int23_mem_span_iff, DiscreteHyper.val_binPow (n := 3)] at hpow
    have h2 : (2 : ℤ) ∣ z.val :=
      Int.prime_two.dvd_of_dvd_pow (dvd_trans ⟨6, by decide⟩ hpow)
    have h3 : (3 : ℤ) ∣ z.val :=
      Int.prime_three.dvd_of_dvd_pow (dvd_trans ⟨4, by decide⟩ hpow)
    exact int_dvd_six_of_dvd_two_three h2 h3
  · rw [int23_mem_span_iff, DiscreteHyper.val_binPow (n := 3)]
    rcases h6 with ⟨q, hq⟩
    exact ⟨3 * q ^ 2, by rw [hq]; ring⟩

/-- The hyperideal `⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)` is `S`-primary for `S = {3^k}`, yet
neither 3-ary primary nor 3-ary `S`-prime. -/
theorem int23_span12_isNarySPrimary_not_isNaryPrimary :
    let I : MNHyperideal (DiscreteHyper ℤ) 2 3 := MNHyperideal.span (m := 2) (n := 3) {⟨12⟩}
    let S : Set (DiscreteHyper ℤ) := {x | ∃ k : ℕ, x.val = (3 : ℤ) ^ k}
    IsNaryMultiplicative 3 S ∧ (1 : DiscreteHyper ℤ) ∈ S ∧
      IsNarySPrimary S I ∧ ¬ IsNaryPrimary I ∧ ¬ IsNarySPrime S I := by
  intro I S
  have hS : IsNaryMultiplicative 3 S := by
    refine ⟨⟨1, ⟨0, rfl⟩⟩, fun x hx ↦ ?_⟩
    choose k hk using hx
    refine ⟨k 0 + k 1 + k 2, ?_⟩
    rw [DiscreteHyper.val_nmul, Fin.prod_univ_three, hk 0, hk 1, hk 2, pow_add, pow_add]
  have h1S : (1 : DiscreteHyper ℤ) ∈ S := ⟨0, rfl⟩
  have hdisj : Disjoint (I : Set (DiscreteHyper ℤ)) S := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨k, hxk⟩
    rw [SetLike.mem_coe, int23_mem_span_iff, hxk] at hxI
    have h2 : (2 : ℤ) ∣ (3 : ℤ) ^ k := dvd_trans ⟨6, by decide⟩ hxI
    have h23 : (2 : ℤ) ∣ 3 := Int.prime_two.dvd_of_dvd_pow h2
    exact absurd h23 (by decide)
  have hSprimary : IsNarySPrimary S I := by
    refine isNarySPrimary_iff_binMul.mpr ⟨hdisj, ⟨3⟩, ⟨1, rfl⟩, fun a b hab ↦ ?_⟩
    rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)] at hab
    have h4 : (4 : ℤ) ∣ a.val * b.val := dvd_trans ⟨3, by decide⟩ hab
    by_cases h2b : (2 : ℤ) ∣ b.val
    · right
      rw [int23_span12_radical_eq_span6, int23_mem_span_iff,
        DiscreteHyper.val_binMul (n := 3)]
      rcases h2b with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
    · left
      have ha4 : (4 : ℤ) ∣ a.val := by
        rcases Int.prime_two.dvd_or_dvd (dvd_trans ⟨2, by decide⟩ h4) with ha2 | hb2
        · rcases ha2 with ⟨a', ha'⟩
          rw [ha', show (4 : ℤ) = 2 * 2 by decide] at h4
          have h2ab : (2 : ℤ) ∣ a' * b.val := by
            rcases h4 with ⟨q, hq⟩
            exact ⟨q, by linarith⟩
          rcases Int.prime_two.dvd_or_dvd h2ab with ha'2 | hb2
          · rcases ha'2 with ⟨r, rfl⟩
            exact ⟨r, by linarith⟩
          · exact absurd hb2 h2b
        · exact absurd hb2 h2b
      rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)]
      rcases ha4 with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
  have hnotprimary : ¬ IsNaryPrimary I := by
    intro hp
    have hab : NaryMul.binMul 3 (⟨4⟩ : DiscreteHyper ℤ) ⟨3⟩ ∈ I := by
      rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3)]
      norm_num
    rcases (isNaryPrimary_iff_binMul.mp hp).2 _ _ hab with ha | hb
    · rw [int23_mem_span_iff] at ha
      exact absurd ha (by decide)
    · rw [int23_span12_radical_eq_span6, int23_mem_span_iff] at hb
      exact absurd hb (by decide)
  have hnotSprime : ¬ IsNarySPrime S I := by
    intro hsp
    rcases hsp.2 with ⟨s, ⟨k, hsk⟩, hmem⟩
    have hnm : NaryMul.nmul ![⟨2⟩, ⟨2⟩, (⟨3⟩ : DiscreteHyper ℤ)] ∈ I := by
      rw [int23_mem_span_iff, DiscreteHyper.val_nmul, Fin.prod_univ_three]
      norm_num
    rcases hmem _ hnm with ⟨i, hi⟩
    rw [int23_mem_span_iff, DiscreteHyper.val_binMul (n := 3), hsk] at hi
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      have h4 : (4 : ℤ) ∣ (3 : ℤ) ^ k * 2 := dvd_trans ⟨3, by decide⟩ hi
      rcases h4 with ⟨q, hq⟩
      have h23k : (2 : ℤ) ∣ (3 : ℤ) ^ k := ⟨q, by linarith⟩
      exact absurd (Int.prime_two.dvd_of_dvd_pow h23k) (by decide)
    | ⟨2, _⟩ =>
      have h4 : (4 : ℤ) ∣ (3 : ℤ) ^ k * 3 := dvd_trans ⟨3, by decide⟩ hi
      have h2 : (2 : ℤ) ∣ (3 : ℤ) ^ (k + 1) := by
        rw [pow_succ]
        exact dvd_trans ⟨2, by decide⟩ h4
      exact absurd (Int.prime_two.dvd_of_dvd_pow h2) (by decide)
  exact ⟨hS, h1S, hSprimary, hnotprimary, hnotSprime⟩

/-- Joint non-vacuity witness for localization and radical $S$-primeness on a non-primary,
non-$S$-prime hyperideal `⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)`. -/
theorem int23_span12_localization_witness :
    let I : MNHyperideal (DiscreteHyper ℤ) 2 3 := MNHyperideal.span (m := 2) (n := 3) {⟨12⟩}
    let S : Set (DiscreteHyper ℤ) := {x | ∃ k : ℕ, x.val = (3 : ℤ) ^ k}
    ∃ (hS : IsNaryMultiplicative 3 S) (h1 : (1 : DiscreteHyper ℤ) ∈ S),
      IsNaryPrimary (LocalizationMN.ideal hS h1 I) ∧
      IsNarySPrime S (hyperidealRadical I) := by
  have h := int23_span12_isNarySPrimary_not_isNaryPrimary
  exact ⟨h.1, h.2.1, localization_isNaryPrimary h.1 h.2.1 h.2.2.1,
    h.2.2.1.hyperidealRadical_isNarySPrime h.1⟩

/-! ### Section 4: Existential-Index Primary / $S$-Primary Errata Counterexamples -/

/-- Literal existential-index primary condition from Section 2 (`main.tex` line 201). -/
def IsNaryPrimaryExist {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n]
    [One R] [UnitalCommKrasnerMNHyperring R m n] (I : MNHyperideal R m n) : Prop :=
  I.IsProper ∧ ∀ x : Fin n → R, NaryMul.nmul x ∈ I →
    ∃ i : Fin n, x i ∉ I → NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I

/-- Strengthened existential-index primary condition (`x i ∈ I ∨ nmul (update x i 1) ∈ √I` for
some `i`). -/
def IsNaryPrimaryExistStrong {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m]
    [CommNarySemigroup R n] [One R] [UnitalCommKrasnerMNHyperring R m n]
    (I : MNHyperideal R m n) : Prop :=
  I.IsProper ∧ ∀ x : Fin n → R, NaryMul.nmul x ∈ I →
    ∃ i : Fin n, x i ∈ I ∨ NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I

/-- Literal existential-index $S$-primary condition from Section 4 (`main.tex` line 409). -/
def IsNarySPrimaryExist {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n]
    [One R] [UnitalCommKrasnerMNHyperring R m n] (S : Set R) (I : MNHyperideal R m n) : Prop :=
  Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ x : Fin n → R, NaryMul.nmul x ∈ I →
    ∃ i : Fin n, NaryMul.binMul n s (x i) ∈ I ∨
      NaryMul.nmul (Function.update x i s) ∈ hyperidealRadical I

/-- **Erratum witness (Section 2, line 201)**: `I = ⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)`
satisfies the strengthened existential-index primary definition. -/
theorem int23_span12_isNaryPrimaryExistStrong :
    IsNaryPrimaryExistStrong
      (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) := by
  refine ⟨MNHyperideal.isProper_iff_one_notMem.mpr (by
    rw [int23_mem_span_iff]; decide), fun x hx ↦ ?_⟩
  rw [int23_mem_span_iff, DiscreteHyper.val_nmul, Fin.prod_univ_three] at hx
  have hnm_upd : ∀ i : Fin 3, (NaryMul.nmul (Function.update x i 1)).val =
      match i with
      | ⟨0, _⟩ => (x 1).val * (x 2).val
      | ⟨1, _⟩ => (x 0).val * (x 2).val
      | ⟨2, _⟩ => (x 0).val * (x 1).val := fun i ↦ by
    rw [DiscreteHyper.val_nmul, Fin.prod_univ_three]
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  have hrad_iff : ∀ i : Fin 3,
      NaryMul.nmul (Function.update x i 1) ∈
        hyperidealRadical (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) ↔
      (6 : ℤ) ∣ (match i with
        | ⟨0, _⟩ => (x 1).val * (x 2).val
        | ⟨1, _⟩ => (x 0).val * (x 2).val
        | ⟨2, _⟩ => (x 0).val * (x 1).val) := fun i ↦ by
    rw [int23_span12_radical_eq_span6, int23_mem_span_iff, hnm_upd i]
  have h4 : (4 : ℤ) ∣ (x 0).val * (x 1).val * (x 2).val := dvd_trans ⟨3, by decide⟩ hx
  have h3 : (3 : ℤ) ∣ (x 0).val * (x 1).val * (x 2).val := dvd_trans ⟨4, by decide⟩ hx
  have h4_single : ∀ a b c : ℤ, (4 : ℤ) ∣ a * b * c → ¬((2 : ℤ) ∣ b) → ¬((2 : ℤ) ∣ c) →
      (4 : ℤ) ∣ a := by
    intro a b c habc hnb hnc
    rcases Int.prime_two.dvd_or_dvd (dvd_trans ⟨2, by decide⟩ habc) with ha0 | hc
    · rcases Int.prime_two.dvd_or_dvd ha0 with ha2 | hb
      · rcases ha2 with ⟨a', rfl⟩
        have h2' : (2 : ℤ) ∣ a' * b * c := by
          rcases habc with ⟨q, hq⟩
          exact ⟨q, by linarith⟩
        rcases Int.prime_two.dvd_or_dvd h2' with h01 | hc
        · rcases Int.prime_two.dvd_or_dvd h01 with ha' | hb
          · rcases ha' with ⟨r, rfl⟩; exact ⟨r, by ring⟩
          · exact absurd hb hnb
        · exact absurd hc hnc
      · exact absurd hb hnb
    · exact absurd hc hnc
  rcases Int.prime_three.dvd_or_dvd h3 with h3_01 | h3_2
  · rcases Int.prime_three.dvd_or_dvd h3_01 with h3_0 | h3_1
    · by_cases h2_1 : (2 : ℤ) ∣ (x 1).val
      · exact ⟨2, .inr ((hrad_iff 2).mpr (by
          rcases h3_0 with ⟨p, hp⟩; rcases h2_1 with ⟨q, hq⟩
          exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
      · by_cases h2_2 : (2 : ℤ) ∣ (x 2).val
        · exact ⟨1, .inr ((hrad_iff 1).mpr (by
            rcases h3_0 with ⟨p, hp⟩; rcases h2_2 with ⟨q, hq⟩
            exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
        · exact ⟨0, .inl (int23_mem_span_iff.mpr
            (int_dvd_twelve_of_dvd_four_three (h4_single _ _ _ h4 h2_1 h2_2) h3_0))⟩
    · by_cases h2_0 : (2 : ℤ) ∣ (x 0).val
      · exact ⟨2, .inr ((hrad_iff 2).mpr (by
          rcases h2_0 with ⟨p, hp⟩; rcases h3_1 with ⟨q, hq⟩
          exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
      · by_cases h2_2 : (2 : ℤ) ∣ (x 2).val
        · exact ⟨0, .inr ((hrad_iff 0).mpr (by
            rcases h3_1 with ⟨p, hp⟩; rcases h2_2 with ⟨q, hq⟩
            exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
        · have h4' : (4 : ℤ) ∣ (x 1).val * (x 0).val * (x 2).val := by
            simpa [mul_comm, mul_left_comm] using h4
          exact ⟨1, .inl (int23_mem_span_iff.mpr
            (int_dvd_twelve_of_dvd_four_three (h4_single _ _ _ h4' h2_0 h2_2) h3_1))⟩
  · by_cases h2_0 : (2 : ℤ) ∣ (x 0).val
    · exact ⟨1, .inr ((hrad_iff 1).mpr (by
        rcases h2_0 with ⟨p, hp⟩; rcases h3_2 with ⟨q, hq⟩
        exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
    · by_cases h2_1 : (2 : ℤ) ∣ (x 1).val
      · exact ⟨0, .inr ((hrad_iff 0).mpr (by
          rcases h2_1 with ⟨p, hp⟩; rcases h3_2 with ⟨q, hq⟩
          exact ⟨p * q, by dsimp; rw [hp, hq]; ring⟩))⟩
      · have h4' : (4 : ℤ) ∣ (x 2).val * (x 0).val * (x 1).val := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using h4
        exact ⟨2, .inl (int23_mem_span_iff.mpr
          (int_dvd_twelve_of_dvd_four_three (h4_single _ _ _ h4' h2_0 h2_1) h3_2))⟩

/-- `I = ⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)` satisfies the literal existential-index primary
definition (`main.tex` line 201). -/
theorem int23_span12_isNaryPrimaryExist :
    IsNaryPrimaryExist (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) := by
  rcases int23_span12_isNaryPrimaryExistStrong with ⟨hprop, hmem⟩
  refine ⟨hprop, fun x hx ↦ ?_⟩
  rcases hmem x hx with ⟨i, hi⟩
  exact ⟨i, fun hnot ↦ hi.resolve_left hnot⟩

/-- **Erratum witness (Section 4, line 409)**: `I = ⟨12⟩` in `DiscreteHyper ℤ` at `(2,3)`
satisfies the existential-index `{1}`-primary definition. -/
theorem int23_span12_isNarySPrimaryExist_one :
    IsNarySPrimaryExist ({1} : Set (DiscreteHyper ℤ))
      (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) := by
  rcases int23_span12_isNaryPrimaryExistStrong with ⟨hprop, hmem⟩
  refine ⟨Set.disjoint_singleton_right.mpr hprop.one_notMem, 1, rfl, fun x hx ↦ ?_⟩
  rcases hmem x hx with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  simpa [UnitalCommKrasnerMNHyperring.one_binMul (m := 2)] using hi

/-- **Erratum contradiction (line 203 & line 428)**: the radical `√⟨12⟩ = ⟨6⟩` is neither 3-ary
prime nor 3-ary `{1}`-prime, refuting Theorem 4.28 and Section 4's radical theorem under
existential-index quantification. -/
theorem int23_span12_radical_not_isNaryPrime :
    ¬ IsNaryPrime (hyperidealRadical
      (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)}))) := by
  intro hp
  rw [int23_span12_radical_eq_span6] at hp
  have hnm : NaryMul.nmul ![⟨2⟩, ⟨3⟩, (1 : DiscreteHyper ℤ)] ∈
      MNHyperideal.span (m := 2) (n := 3) ({(⟨6⟩ : DiscreteHyper ℤ)}) := by
    rw [int23_mem_span_iff, DiscreteHyper.val_nmul, Fin.prod_univ_three]
    norm_num
  rcases hp.nmul_mem hnm with ⟨i, hi⟩
  rw [int23_mem_span_iff] at hi
  exact absurd hi (by decide +revert)

/-- Under `S = {1} ⊆ unitSet`, existential-index `{1}`-primarity holds for `⟨12⟩` while both
universal `IsNarySPrimary {1} ⟨12⟩` and `IsNaryPrimary ⟨12⟩` fail (separating lines 416 and 419
from the existential phrasing). -/
theorem int23_span12_not_isNarySPrimary_one :
    ¬ IsNarySPrimary ({1} : Set (DiscreteHyper ℤ))
        (MNHyperideal.span (m := 2) (n := 3) ({(⟨12⟩ : DiscreteHyper ℤ)})) ∧
      ¬ IsNarySPrime ({1} : Set (DiscreteHyper ℤ))
        (hyperidealRadical (MNHyperideal.span (m := 2) (n := 3)
          ({(⟨12⟩ : DiscreteHyper ℤ)}))) := by
  constructor
  · intro hsp
    have hnotp := int23_span12_isNarySPrimary_not_isNaryPrimary.2.2.2.1
    have h1 : IsNaryMultiplicative 3 ({1} : Set (DiscreteHyper ℤ)) :=
      ⟨⟨1, rfl⟩, fun x hx ↦ by
        ext; rw [DiscreteHyper.val_nmul, Fin.prod_univ_three]
        rw [Set.mem_singleton_iff.mp (hx 0), Set.mem_singleton_iff.mp (hx 1),
          Set.mem_singleton_iff.mp (hx 2)]
        rfl⟩
    have hsub : ({1} : Set (DiscreteHyper ℤ)) ⊆ unitSet (DiscreteHyper ℤ) 3 := by
      rintro _ rfl; exact ⟨1, UnitalCommKrasnerMNHyperring.one_binMul (m := 2) 1⟩
    exact hnotp ((isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet h1 hsub).mp hsp)
  · intro hspr
    exact int23_span12_radical_not_isNaryPrime (isNarySPrime_singleton_one.mp hspr)

end DiscreteZ23

/-! ### Section 5: Quotient Theorem `\ref{51}` $\bar{S}$ Erratum (`DiscreteHyper ℤ`) -/

section QuotientSErratum

private lemma int33_hadd_three (a b c : DiscreteHyper ℤ) :
    NaryHyperAdd.hadd ![a, b, c] = {⟨a.val + b.val + c.val⟩} := by
  ext z
  rw [DiscreteHyper.mem_nhadd_iff, Fin.sum_univ_three, Set.mem_singleton_iff,
    DiscreteHyper.ext_iff]
  simp [add_assoc]

/-- The literal quotient subset `\bar{S}` printed in Theorem `\ref{51}` (`main.tex` line 335),
instantiated at `m = n = 3`, `i = 2`, `J = ⊥`, and `S = {1}` on `DiscreteHyper ℤ`. -/
def paperQuotS : Set (QuotientMN (⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3)) :=
  {z | ∃ s₁ ∈ ({1} : Set (DiscreteHyper ℤ)), ∃ s₃ ∈ ({1} : Set (DiscreteHyper ℤ)),
    z ∈ NaryHyperAdd.hadd
      ![QuotientMN.mk ⊥ s₁, QuotientMN.mk ⊥ 0, QuotientMN.mk ⊥ s₃]}

/-- **Erratum witness (Section 3, Theorem `\ref{51}`, line 335)**: on `DiscreteHyper ℤ` at
`(3,3)` with `J = ⊥` and 3-ary multiplicative `S = {1}`, `paperQuotS` equals `{mk ⊥ ⟨2⟩}` and
is not 3-ary multiplicative (`2 * 2 * 2 = 8 ∉ paperQuotS`). -/
theorem paperQuotS_not_isNaryMultiplicative :
    IsNaryMultiplicative 3 ({1} : Set (DiscreteHyper ℤ)) ∧
      Disjoint ((⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) : Set _)
        ({1} : Set (DiscreteHyper ℤ)) ∧
      ¬ IsNaryMultiplicative 3 paperQuotS := by
  have hS : IsNaryMultiplicative 3 ({1} : Set (DiscreteHyper ℤ)) :=
    ⟨⟨1, rfl⟩, fun x hx ↦ by
      ext; rw [DiscreteHyper.val_nmul, Fin.prod_univ_three]
      rw [Set.mem_singleton_iff.mp (hx 0), Set.mem_singleton_iff.mp (hx 1),
        Set.mem_singleton_iff.mp (hx 2)]
      rfl⟩
  have hdisj : Disjoint ((⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) : Set _)
      ({1} : Set (DiscreteHyper ℤ)) := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe, MNHyperideal.mem_bot,
      DiscreteHyper.ext_iff]
    decide
  have helem : ∀ z, z ∈ paperQuotS ↔ z = QuotientMN.mk ⊥ ⟨2⟩ := fun z ↦ by
    simp only [paperQuotS, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s₁, rfl, s₃, rfl, hz⟩
      have hvec : ![QuotientMN.mk (⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) 1,
          QuotientMN.mk ⊥ 0, QuotientMN.mk ⊥ 1] =
          fun i ↦ QuotientMN.mk ⊥ (![1, 0, 1] i) := by
        ext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      rw [hvec, QuotientMN.hadd_mk, int33_hadd_three] at hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [Set.mem_singleton_iff] at hw
      subst hw; rfl
    · rintro rfl
      refine ⟨1, rfl, 1, rfl, ?_⟩
      have hvec : ![QuotientMN.mk (⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) 1,
          QuotientMN.mk ⊥ 0, QuotientMN.mk ⊥ 1] =
          fun i ↦ QuotientMN.mk ⊥ (![1, 0, 1] i) := by
        ext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      rw [hvec, QuotientMN.hadd_mk, int33_hadd_three]
      exact ⟨⟨2⟩, rfl, rfl⟩
  refine ⟨hS, hdisj, fun hmult ↦ ?_⟩
  have h8 : NaryMul.nmul (fun _ : Fin 3 ↦
      QuotientMN.mk (⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) ⟨2⟩) ∈ paperQuotS :=
    hmult.nmul_mem fun _ ↦ (helem _).mpr rfl
  rw [QuotientMN.nmul_mk, helem, QuotientMN.mk_eq_mk_iff, cosetRel_def] at h8
  rcases h8 with ⟨j, hj, h8'⟩
  rw [MNHyperideal.mem_bot] at hj; subst hj
  rw [NaryHyperAdd.binHadd_zero, Set.mem_singleton_iff] at h8'
  have hv := congrArg DiscreteHyper.val h8'
  rw [DiscreteHyper.val_nmul, Fin.prod_univ_three] at hv
  exact absurd hv (by decide)

/-- In contrast, the canonical image `QuotientMN.mkHom ⊥ '' {1}` is 3-ary multiplicative. -/
theorem canonicalQuotS_isNaryMultiplicative :
    IsNaryMultiplicative 3
      (QuotientMN.mkHom (⊥ : MNHyperideal (DiscreteHyper ℤ) 3 3) '' {1}) := by
  have hS : IsNaryMultiplicative 3 ({1} : Set (DiscreteHyper ℤ)) :=
    ⟨⟨1, rfl⟩, fun x hx ↦ by
      ext; rw [DiscreteHyper.val_nmul, Fin.prod_univ_three]
      rw [Set.mem_singleton_iff.mp (hx 0), Set.mem_singleton_iff.mp (hx 1),
        Set.mem_singleton_iff.mp (hx 2)]
      rfl⟩
  exact hS.image _

end QuotientSErratum

end Papers.arxiv_2205_15318

end
