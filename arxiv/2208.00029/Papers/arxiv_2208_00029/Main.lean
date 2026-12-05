module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import Papers.arxiv_2208_00029.Regular
public import Papers.arxiv_2208_00029.Unfolding
public import Papers.arxiv_2208_00029.UpperBounds
public import Papers.arxiv_2208_00029.CollisionDegree
public import Papers.arxiv_2208_00029.SherstovDual
public import Papers.arxiv_2208_00029.SherstovLifting
public import Papers.arxiv_2208_00029.SearchReduction
import Papers.arxiv_2208_00029.QuantumOps
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Communication Complexity of Collision

This module assembles the headline results of Mika Göös and Siddhartha Jain, *Communication
Complexity of Collision* (`arXiv:2208.00029`, `collision.tex`), unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Lemma 7** (`lem:lift`, `collision.tex:265-270`): `R_{1/3}(Col_N ∘ Ver) = Ω(N^{1/3})`
  (`col_ver_randomized_lower_bound`) and `Q*_{1/3}(Col_N ∘ Ver) = Ω(N^{1/3})`
  (`col_ver_quantum_lower_bound`), combining Aaronson–Shi–Kutin (`col_approxDegree_lower_bound`)
  with Sherstov's randomized and quantum `Ver`-lifting theorems.
* **Theorem 1** (`thm:main`, `collision.tex:170-172`): for every `m ≥ 1` (`N = 2 ^ (2 * m)`),
  `R_{1/3}(BiCol_N) = Ω(N^{1/12})` (`biCol_randomized_lower_bound`) and
  `Q*_{1/3}(BiCol_N) = Ω(N^{1/12})` (`biCol_quantum_lower_bound`), obtained by combining Lemma 7,
  Theorem 8 (`col_compose_rectangularReduces_biCol`), and the 4×-duplication reduction
  `biCol_le_biCol_succ` covering odd `m` and `m = 1`.
* **Theorem 2** (`thm:search`, `collision.tex:187-189`): for every `m ≥ 1` (`N = 2 ^ (2 * m)`),
  `R_{1/3}(BiPHP^{2N}_N) = Ω(N^{1/12})` (`biPHP_randomized_lower_bound`) and
  `Q*_{1/3}(BiPHP^{2N}_N) = Ω(N^{1/12})` (`biPHP_quantum_lower_bound`, unconditionally at error
  `1 / 3`, together with `biPHP_quantum_lower_bound_one_fifth` via the pure-`O(q)` error-`1 / 5`
  reduction).
* Concrete non-degenerate joint non-vacuity witnesses for `BiCol_N`, `BiPHP^{2N}_N`, and
  `QuantumProtocol`.

## Main results

* `Papers.arxiv_2208_00029.col_ver_randomized_lower_bound`,
  `Papers.arxiv_2208_00029.col_ver_quantum_lower_bound`: Lemma 7 (`lem:lift`).
* `Papers.arxiv_2208_00029.biCol_randomized_lower_bound`,
  `Papers.arxiv_2208_00029.biCol_quantum_lower_bound`: Theorem 1 (`thm:main`).
* `Papers.arxiv_2208_00029.biPHP_randomized_lower_bound`,
  `Papers.arxiv_2208_00029.biPHP_quantum_lower_bound`: Theorem 2 (`thm:search`).
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Cslib.Probability Finset Matrix
open scoped ComplexOrder

/-! ### Rectangular-reduction helpers and 4×-duplication `BiCol_N ≤ BiCol_{4N}` -/

/-- Transitivity of rectangular reductions. -/
theorem RectangularReduces.trans {X Y X' Y' X'' Y'' Z : Type*}
    {f : X → Y → Z} {g : X' → Y' → Z} {h : X'' → Y'' → Z}
    (h1 : RectangularReduces f g) (h2 : RectangularReduces g h) :
    RectangularReduces f h := by
  obtain ⟨a₁, b₁, h₁⟩ := h1
  obtain ⟨a₂, b₂, h₂⟩ := h2
  exact ⟨a₂ ∘ a₁, b₂ ∘ b₁, fun x y => (h₁ x y).trans (h₂ (a₁ x) (b₁ y))⟩

/-- Equivalence between `partialCompose (colBoolFn n) ver` and `colCompose verBits n`. -/
theorem colBoolFn_ver_rectangularReduces_colCompose_verBits (n : ℕ) :
    RectangularReduces (partialCompose (colBoolFn n) ver) (colCompose verBits n) := by
  refine ⟨fun a j i => bitString2EquivZMod4.symm (a (j, i)),
    fun b j i => bitString2EquivZMod4.symm (b (j, i)), fun a b => ?_⟩
  rw [partialCompose_apply, colBoolFn_apply, colCompose_apply]
  congr 1
  funext j i
  simp [gadgetVec_apply, verBits_apply]

/-- Combined rectangular reduction `Col_{2^n} ∘ Ver ≤ BiCol_{2^{4n}}` (Theorem 8 applied to `Ver`
via Lemma 6). -/
theorem colCompose_ver_rectangularReduces_biCol (n : ℕ) :
    RectangularReduces (partialCompose (colBoolFn n) ver) (biColFn (2 * n)) :=
  (colBoolFn_ver_rectangularReduces_colCompose_verBits n).trans
    (col_compose_rectangularReduces_biCol (k := 2) (by omega) verBits_isRegular)

private theorem fin_cons_eq_iff {m : ℕ} {a b : Bool} {u v : BitString m} :
    (Fin.cons a u : BitString (m + 1)) = (Fin.cons b v : BitString (m + 1)) ↔ a = b ∧ u = v := by
  constructor
  · intro h
    refine ⟨by simpa using congrFun h 0, funext fun j => ?_⟩
    simpa using congrFun h j.succ
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 4×-duplication rectangular reduction `BiCol_N ≤ BiCol_{4N}` (`m → m + 1`): prepending the pair
`(a, b) ∈ {0, 1}²` as the most significant bits of Alice's and Bob's half-numbers makes four
disjoint copies of the original `BiCol` instance with identical fiber multiplicities. -/
theorem biCol_le_biCol_succ (m : ℕ) :
    RectangularReduces (biColFn m) (biColFn (m + 1)) := by
  classical
  let e : Fin (2 ^ (2 * (m + 1))) ≃ (Bool × Bool) × Fin (2 ^ (2 * m)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring)
  let mapA : (Fin (2 ^ (2 * m)) → BitString m) → (Fin (2 ^ (2 * (m + 1))) → BitString (m + 1)) :=
    fun x idx => Fin.cons (e idx).1.1 (x (e idx).2)
  let mapB : (Fin (2 ^ (2 * m)) → BitString m) → (Fin (2 ^ (2 * (m + 1))) → BitString (m + 1)) :=
    fun y idx => Fin.cons (e idx).1.2 (y (e idx).2)
  refine ⟨mapA, mapB, fun x y => ?_⟩
  have hfib : ∀ idx : Fin (2 ^ (2 * (m + 1))),
      (Finset.univ.filter fun j =>
        concatHalf (mapA x) (mapB y) j = concatHalf (mapA x) (mapB y) idx).card =
      (Finset.univ.filter fun i => concatHalf x y i = concatHalf x y (e idx).2).card := by
    intro idx
    refine Finset.card_bij (fun j _ => (e j).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatHalf_eq_iff, mapA, mapB,
        fin_cons_eq_iff] at hj ⊢
      exact ⟨hj.1.2, hj.2.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatHalf_eq_iff, mapA, mapB,
        fin_cons_eq_iff] at hj₁ hj₂
      exact e.injective (Prod.ext (Prod.ext (hj₁.1.1.trans hj₂.1.1.symm)
        (hj₁.2.1.trans hj₂.2.1.symm)) heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatHalf_eq_iff] at hi
      refine ⟨e.symm ((e idx).1, i), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatHalf_eq_iff, mapA, mapB,
        Equiv.apply_symm_apply]
      exact ⟨by rw [hi.1], by rw [hi.2]⟩
  have h1 : IsOneToOne (concatHalf (mapA x) (mapB y)) ↔ IsOneToOne (concatHalf x y) := by
    constructor
    · intro h i
      have h' := h (e.symm ((false, false), i))
      rw [hfib, Equiv.apply_symm_apply] at h'
      exact h'
    · intro h idx
      rw [hfib]
      exact h (e idx).2
  have h2 : IsTwoToOne (concatHalf (mapA x) (mapB y)) ↔ IsTwoToOne (concatHalf x y) := by
    constructor
    · intro h i
      have h' := h (e.symm ((false, false), i))
      rw [hfib, Equiv.apply_symm_apply] at h'
      exact h'
    · intro h idx
      rw [hfib]
      exact h (e idx).2
  rw [biColFn_apply, biColFn_apply]
  exact colFn_eq_of_iff h1.symm h2.symm

/-! ### Zero-bit and zero-qubit impossibility for `BiCol_N` and `BiPHP^{2N}_N` (`m ≥ 1`) -/

private theorem protocol_run_eq_of_depth_zero {X Y Z : Type*} {p : Protocol X Y Z}
    (hp : p.depth = 0) (x₁ x₂ : X) (y : Y) : p.run x₁ y = p.run x₂ y := by
  cases p with
  | output v => rfl
  | alice f next => simp [Protocol.depth] at hp
  | bob f next => simp [Protocol.depth] at hp

private theorem exists_biCol_pair_same_bob {m : ℕ} (hm : 1 ≤ m) :
    ∃ (x₁ x₂ y : Fin (2 ^ (2 * m)) → BitString m),
      biColFn m x₁ y = some false ∧ biColFn m x₂ y = some true := by
  classical
  let e : Fin (2 ^ (2 * m)) ≃ BitString m × BitString m :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, BitString.card, ← pow_add, two_mul])
  let x₁ : Fin (2 ^ (2 * m)) → BitString m := fun i => (e i).1
  let y : Fin (2 ^ (2 * m)) → BitString m := fun i => (e i).2
  let zeroBit0 (u : BitString m) : BitString m :=
    fun j => if j = ⟨0, by omega⟩ then false else u j
  let flipBit0 (u : BitString m) : BitString m :=
    fun j => if j = ⟨0, by omega⟩ then !u j else u j
  let x₂ : Fin (2 ^ (2 * m)) → BitString m := fun i => zeroBit0 (e i).1
  refine ⟨x₁, x₂, y, ?_, ?_⟩
  · rw [biColFn_apply, colFn_eq_some_false_iff, isOneToOne_iff_injective]
    intro i j hij
    have ⟨hx, hy⟩ := (concatHalf_eq_iff x₁ y i j).mp hij
    exact e.injective (Prod.ext hx hy)
  · rw [biColFn_apply, @colFn_eq_some_true_iff _ _ _ ⟨⟨0, by positivity⟩⟩ _]
    intro i
    let i' : Fin (2 ^ (2 * m)) := e.symm (flipBit0 (e i).1, (e i).2)
    have hne : i' ≠ i := by
      intro h
      have h1 := congrArg (fun k => (e k).1 ⟨0, by omega⟩) h
      simp only [i', Equiv.apply_symm_apply, flipBit0, ↓reduceIte] at h1
      cases hbit : (e i).1 ⟨0, by omega⟩ <;> simp [hbit] at h1
    have hfilt : (Finset.univ.filter fun j => concatHalf x₂ y j = concatHalf x₂ y i) = {i, i'} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, concatHalf_eq_iff, x₂, y]
      constructor
      · rintro ⟨hx, hy⟩
        by_cases h0 : (e j).1 ⟨0, by omega⟩ = (e i).1 ⟨0, by omega⟩
        · left
          apply e.injective
          refine Prod.ext (funext fun k => ?_) hy
          by_cases hk : k = ⟨0, by omega⟩
          · subst hk; exact h0
          · have := congrFun hx k
            simpa [zeroBit0, hk] using this
        · right
          apply e.injective
          refine Prod.ext (funext fun k => ?_) (by simp [i', hy])
          simp only [i', Equiv.apply_symm_apply, flipBit0]
          by_cases hk : k = ⟨0, by omega⟩
          · subst hk
            simp only [↓reduceIte]
            cases hja : (e j).1 ⟨0, by omega⟩ <;> cases hia : (e i).1 ⟨0, by omega⟩ <;>
              simp_all
          · simp only [hk, ↓reduceIte]
            have := congrFun hx k
            simpa [zeroBit0, hk] using this
      · rintro (rfl | rfl)
        · exact ⟨rfl, rfl⟩
        · refine ⟨funext fun k => ?_, by simp [i']⟩
          simp only [i', Equiv.apply_symm_apply, zeroBit0, flipBit0]
          by_cases hk : k = ⟨0, by omega⟩ <;> simp [hk]
    rw [hfilt, Finset.card_pair hne.symm]

/-- Any public-coin randomized protocol solving `BiCol_N` (`m ≥ 1`) at error `1 / 3` requires at
least `1` bit of communication. -/
theorem one_le_biCol_rand_ecomplexity {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℕ∞) ≤ PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ := by
  obtain ⟨x₁, x₂, y, hx₁, hx₂⟩ := exists_biCol_pair_same_bob hm
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  by_contra hlt
  have hdepth0 : μ.depth = 0 := by
    have : μ.depth < 1 := not_le.mp hlt
    exact Order.lt_one_iff.mp this
  have hsupp0 : ∀ p ∈ μ.support, p.depth = 0 := fun p hp => by
    have hle : (p.depth : ℕ∞) ≤ 0 := hdepth0 ▸ PublicCoin.depth_le_depth hp
    exact Nat.le_zero.mp (Nat.cast_le.mp hle)
  let S₁ : Set (Protocol _ _ Bool) := {p | ¬biColRel m x₁ y (p.run x₁ y)}
  let S₂ : Set (Protocol _ _ Bool) := {p | ¬biColRel m x₂ y (p.run x₂ y)}
  have hcov : μ.support ⊆ S₁ ∪ S₂ := by
    intro p hp
    have hrun := protocol_run_eq_of_depth_zero (hsupp0 p hp) x₁ x₂ y
    cases hb : p.run x₁ y
    · right
      simp only [S₂, Set.mem_ofPred_eq, biColRel_of_eq_some_iff hx₂, ← hrun, hb]
      decide
    · left
      simp only [S₁, Set.mem_ofPred_eq, biColRel_of_eq_some_iff hx₁, hb]
      decide
  have h1 : (1 : ℝ) ≤ (μ.toOuterMeasure S₁).toReal + (μ.toOuterMeasure S₂).toReal := by
    have hunion : (1 : ENNReal) ≤ μ.toOuterMeasure S₁ + μ.toOuterMeasure S₂ := by
      have htot : μ.toOuterMeasure μ.support = 1 := by
        rw [PMF.toOuterMeasure_apply]
        have hEq : ∑' p, μ.support.indicator (⇑μ) p = ∑' p, μ p :=
          tsum_congr fun p => by
            by_cases hp : p ∈ μ.support
            · exact Set.indicator_of_mem hp _
            · rw [Set.indicator_of_notMem hp]
              simp only [PMF.mem_support_iff, not_not] at hp
              exact hp.symm
        rw [hEq, μ.tsum_coe]
      calc (1 : ENNReal) = μ.toOuterMeasure μ.support := htot.symm
        _ ≤ μ.toOuterMeasure (S₁ ∪ S₂) := μ.toOuterMeasure.mono hcov
        _ ≤ μ.toOuterMeasure S₁ + μ.toOuterMeasure S₂ :=
            MeasureTheory.measure_union_le S₁ S₂
    have hle1 : μ.toOuterMeasure S₁ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ S₁
    have hle2 : μ.toOuterMeasure S₂ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ S₂
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hle1, hle2⟩) hunion
    rwa [ENNReal.toReal_one, ENNReal.toReal_add hle1 hle2] at hreal
  have he1 : (μ.toOuterMeasure S₁).toReal ≤ 1 / 3 := hμ x₁ trivial y trivial
  have he2 : (μ.toOuterMeasure S₂).toReal ≤ 1 / 3 := hμ x₂ trivial y trivial
  linarith

/-- Any quantum protocol solving `BiCol_N` (`m ≥ 1`) at error `1 / 3` requires at least `1` qubit
of communication. -/
theorem one_le_biCol_quantum_ecomplexity {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℕ∞) ≤ QuantumProtocol.ecomplexity (1 / 3) (biColRel m) := by
  obtain ⟨x₁, x₂, y, hx₁, hx₂⟩ := exists_biCol_pair_same_bob hm
  refine le_iInf fun ⟨P, hP⟩ => ?_
  by_contra hlt
  have hq0 : P.qubits = 0 := by
    have : P.qubits < 1 := by exact_mod_cast not_le.mp hlt
    omega
  have hst : P.finalState x₁ y = P.finalState x₂ y := by
    rw [QuantumProtocol.finalState_eq_stateAt, QuantumProtocol.finalState_eq_stateAt]
    have hcongr : ∀ x (k : ℕ) (hk : k = 0) (h1 : k ≤ P.qubits) (h2 : 0 ≤ P.qubits),
        P.stateAt x y k h1 = P.stateAt x y 0 h2 := by
      intro x k hk h1 h2; subst hk; rfl
    rw [hcongr x₁ P.qubits hq0 le_rfl (by omega), hcongr x₂ P.qubits hq0 le_rfl (by omega)]
    rfl
  have hout : ∀ z, P.outProb x₂ y z = P.outProb x₁ y z := fun z => by
    rw [QuantumProtocol.outProb_eq_re_sum, QuantumProtocol.outProb_eq_re_sum, hst]
  have he1 : P.outProb x₁ y true ≤ 1 / 3 := by
    have h : P.errorProb (partialRel (biColFn m)) x₁ y ≤ 1 / 3 := hP x₁ y
    rwa [P.errorProb_bool_of_eq_some_false hx₁] at h
  have he2 : P.outProb x₁ y false ≤ 1 / 3 := by
    have h : P.errorProb (partialRel (biColFn m)) x₂ y ≤ 1 / 3 := hP x₂ y
    rw [P.errorProb_bool_of_eq_some_true hx₂, hout false] at h
    exact h
  linarith [P.outProb_bool_add x₁ y]

/-- Any public-coin randomized protocol solving `BiPHP^{2N}_N` (`m ≥ 1`) at error `1 / 3` requires
at least `1` bit of communication. -/
theorem one_le_biPHP_rand_ecomplexity {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℕ∞) ≤ PublicCoin.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) Set.univ Set.univ := by
  classical
  let N := 2 ^ (2 * m)
  let e : Fin (2 * N) ≃ BitString m × BitString m × Bool :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, BitString.card, Fintype.card_bool]
      have : 2 * 2 ^ (2 * m) = 2 ^ m * (2 ^ m * 2) := by
        rw [two_mul m, pow_add]; ring
      exact this)
  let flip0 (b : BitString m) : BitString m :=
    fun j => if j = ⟨0, by omega⟩ then !b j else b j
  let y : Fin (2 * N) → BitString m := fun i => (e i).1
  let x₁ : Fin (2 * N) → BitString m := fun i => (e i).2.1
  let x₂ : Fin (2 * N) → BitString m := fun i =>
    if (e i).2.2 = false then (e i).2.1 else flip0 (e i).2.1
  have hdisj : ∀ p : Fin (2 * N) × Fin (2 * N),
      ¬(biPHPRel (2 * N) m x₁ y p ∧ biPHPRel (2 * N) m x₂ y p) := by
    rintro ⟨i, j⟩ ⟨⟨hij, h1⟩, ⟨_, h2⟩⟩
    have ⟨hx1, hy⟩ := (concatHalf_eq_iff x₁ y i j).mp h1
    have ⟨hx2, _⟩ := (concatHalf_eq_iff x₂ y i j).mp h2
    have ha : (e i).1 = (e j).1 := hy
    have hb : (e i).2.1 = (e j).2.1 := hx1
    have hc : (e i).2.2 = (e j).2.2 := by
      by_contra hne
      have hbit := congrFun hx2 ⟨0, by omega⟩
      cases hci : (e i).2.2 <;> cases hcj : (e j).2.2
      · exact hne (hci.trans hcj.symm)
      · simp only [x₂, hci, hcj, ↓reduceIte, Bool.true_eq_false, flip0, hb] at hbit
        cases h0 : (e j).2.1 ⟨0, by omega⟩ <;> simp [h0] at hbit
      · simp only [x₂, hci, hcj, ↓reduceIte, Bool.true_eq_false, flip0, hb] at hbit
        cases h0 : (e j).2.1 ⟨0, by omega⟩ <;> simp [h0] at hbit
      · exact hne (hci.trans hcj.symm)
    exact hij (e.injective (Prod.ext ha (Prod.ext hb hc)))
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  by_contra hlt
  have hdepth0 : μ.depth = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
  have hsupp0 : ∀ p ∈ μ.support, p.depth = 0 := fun p hp =>
    Nat.le_zero.mp (Nat.cast_le.mp (hdepth0 ▸ PublicCoin.depth_le_depth hp))
  let S₁ : Set (Protocol _ _ (Fin (2 * N) × Fin (2 * N))) :=
    {p | ¬biPHPRel (2 * N) m x₁ y (p.run x₁ y)}
  let S₂ : Set (Protocol _ _ (Fin (2 * N) × Fin (2 * N))) :=
    {p | ¬biPHPRel (2 * N) m x₂ y (p.run x₂ y)}
  have hcov : μ.support ⊆ S₁ ∪ S₂ := by
    intro p hp
    have hrun := protocol_run_eq_of_depth_zero (hsupp0 p hp) x₁ x₂ y
    by_cases h1 : biPHPRel (2 * N) m x₁ y (p.run x₁ y)
    · right
      intro h2
      exact hdisj (p.run x₁ y) ⟨h1, hrun ▸ h2⟩
    · left
      exact h1
  have h1 : (1 : ℝ) ≤ (μ.toOuterMeasure S₁).toReal + (μ.toOuterMeasure S₂).toReal := by
    have hunion : (1 : ENNReal) ≤ μ.toOuterMeasure S₁ + μ.toOuterMeasure S₂ := by
      have htot : μ.toOuterMeasure μ.support = 1 := by
        rw [PMF.toOuterMeasure_apply]
        have hEq : ∑' p, μ.support.indicator (⇑μ) p = ∑' p, μ p :=
          tsum_congr fun p => by
            by_cases hp : p ∈ μ.support
            · exact Set.indicator_of_mem hp _
            · rw [Set.indicator_of_notMem hp]
              simp only [PMF.mem_support_iff, not_not] at hp
              exact hp.symm
        rw [hEq, μ.tsum_coe]
      calc (1 : ENNReal) = μ.toOuterMeasure μ.support := htot.symm
        _ ≤ μ.toOuterMeasure (S₁ ∪ S₂) := μ.toOuterMeasure.mono hcov
        _ ≤ μ.toOuterMeasure S₁ + μ.toOuterMeasure S₂ :=
            MeasureTheory.measure_union_le S₁ S₂
    have hle1 : μ.toOuterMeasure S₁ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ S₁
    have hle2 : μ.toOuterMeasure S₂ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ S₂
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hle1, hle2⟩) hunion
    rwa [ENNReal.toReal_one, ENNReal.toReal_add hle1 hle2] at hreal
  have he1 : (μ.toOuterMeasure S₁).toReal ≤ 1 / 3 := hμ x₁ trivial y trivial
  have he2 : (μ.toOuterMeasure S₂).toReal ≤ 1 / 3 := hμ x₂ trivial y trivial
  linarith

/-! ### Lemma 7 (`lem:lift`, `collision.tex:265-270`) -/

/-- **Lemma 7 (randomized)** (`lem:lift`, `collision.tex:265-270`): for every `n ≥ 1` (`N = 2 ^ n`),
`2 ^ n ≤ 10 ^ 16 * (64 * R_{1/3}(Col_N ∘ Ver) + 3) ^ 3`, i.e.
`R_{1/3}(Col_N ∘ Ver) = Ω(N^{1/3})`. -/
theorem col_ver_randomized_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ n : ℕ) : ℕ∞) ≤
      (10 ^ 16 : ℕ) *
        (64 * PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
          Set.univ Set.univ + 3) ^ 3 := by
  let R := PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
    Set.univ Set.univ
  change ((2 ^ n : ℕ) : ℕ∞) ≤ (10 ^ 16 : ℕ) * (64 * R + 3) ^ 3
  by_cases htop : R = ⊤
  · rw [htop]
    have hrhs : ((10 ^ 16 : ℕ) : ℕ∞) * (64 * ⊤ + 3) ^ 3 = ⊤ := by
      have h1 : (64 : ℕ∞) * ⊤ + 3 = ⊤ := by simp
      have h2 : (⊤ : ℕ∞) ^ 3 = ⊤ := by simp [pow_succ]
      rw [h1, h2]
      simp
    rw [hrhs]
    exact le_top
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hc]
  have hlift := sherstov_ver_randomized_lifting (colBoolFn n)
  rw [show PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
    Set.univ Set.univ = (c : ℕ∞) from hc.symm] at hlift
  have hd_le : partialApproxDegree (1 / 3) (colBoolFn n) ≤ 64 * c + 3 := by
    have : (partialApproxDegree (1 / 3) (colBoolFn n) : ℕ∞) ≤ ((64 * c + 3 : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hlift
    exact Nat.cast_le.mp this
  have hdeg := col_approxDegree_lower_bound hn
  have hreal : ((2 ^ n : ℕ) : ℝ) ≤ ((10 ^ 16 * (64 * c + 3) ^ 3 : ℕ) : ℝ) := by
    have hdeg' : (2 : ℝ) ^ n ≤ (10 ^ 16 : ℝ) * ((64 * c + 3 : ℕ) : ℝ) ^ 3 :=
      hdeg.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 3) (by positivity))
    push_cast
    exact hdeg'.trans_eq (by norm_num)
  have hnat : 2 ^ n ≤ 10 ^ 16 * (64 * c + 3) ^ 3 := by exact_mod_cast hreal
  calc ((2 ^ n : ℕ) : ℕ∞) ≤ ((10 ^ 16 * (64 * c + 3) ^ 3 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
    _ = (10 ^ 16 : ℕ) * (64 * (c : ℕ∞) + 3) ^ 3 := by push_cast; rfl

/-- **Lemma 7 (quantum)** (`lem:lift`, `collision.tex:265-270`): for every `n ≥ 1` (`N = 2 ^ n`),
`2 ^ n ≤ 10 ^ 16 * (128 * (Q*_{1/3}(Col_N ∘ Ver) + 1) + 7) ^ 3`, i.e.
`Q*_{1/3}(Col_N ∘ Ver) = Ω(N^{1/3})`. -/
theorem col_ver_quantum_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ n : ℕ) : ℕ∞) ≤
      (10 ^ 16 : ℕ) *
        (128 * (QuantumProtocol.ecomplexity (1 / 3)
          (partialRel (partialCompose (colBoolFn n) ver)) + 1) + 7) ^ 3 := by
  let Q := QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
  change ((2 ^ n : ℕ) : ℕ∞) ≤ (10 ^ 16 : ℕ) * (128 * (Q + 1) + 7) ^ 3
  by_cases htop : Q = ⊤
  · rw [htop]
    have hrhs : ((10 ^ 16 : ℕ) : ℕ∞) * (128 * (⊤ + 1) + 7) ^ 3 = ⊤ := by
      have h1 : (128 : ℕ∞) * (⊤ + 1) + 7 = ⊤ := by simp
      have h2 : (⊤ : ℕ∞) ^ 3 = ⊤ := by simp [pow_succ]
      rw [h1, h2]
      simp
    rw [hrhs]
    exact le_top
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hq]
  have hlift := sherstov_ver_quantum_lifting (colBoolFn n)
  rw [show QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver)) =
    (q : ℕ∞) from hq.symm] at hlift
  have hd_le : partialApproxDegree (1 / 3) (colBoolFn n) ≤ 128 * (q + 1) + 7 := by
    have : (partialApproxDegree (1 / 3) (colBoolFn n) : ℕ∞) ≤ ((128 * (q + 1) + 7 : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hlift
    exact Nat.cast_le.mp this
  have hdeg := col_approxDegree_lower_bound hn
  have hreal : ((2 ^ n : ℕ) : ℝ) ≤ ((10 ^ 16 * (128 * (q + 1) + 7) ^ 3 : ℕ) : ℝ) := by
    have hdeg' : (2 : ℝ) ^ n ≤ (10 ^ 16 : ℝ) * ((128 * (q + 1) + 7 : ℕ) : ℝ) ^ 3 :=
      hdeg.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 3) (by positivity))
    push_cast
    exact hdeg'.trans_eq (by norm_num)
  have hnat : 2 ^ n ≤ 10 ^ 16 * (128 * (q + 1) + 7) ^ 3 := by exact_mod_cast hreal
  calc ((2 ^ n : ℕ) : ℕ∞) ≤ ((10 ^ 16 * (128 * (q + 1) + 7) ^ 3 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
    _ = (10 ^ 16 : ℕ) * (128 * ((q : ℕ∞) + 1) + 7) ^ 3 := by push_cast; rfl

/-! ### Theorem 1 (`thm:main`, `collision.tex:170-172`) -/

/-- **Theorem 1 (randomized)** (`thm:main`, `collision.tex:170-172`): for every `m ≥ 1`
(`N = 2 ^ (2 * m)`, so `N^{1/2} = 2 ^ m` and `N^{1/12} = (2 ^ m)^{1/6}`),
`R_{1/3}(BiCol_N) = Ω(N^{1/12})`, specifically
`2 ^ m ≤ 2 * (10 ^ 16 * 67 ^ 3) ^ 2 * R_{1/3}(BiCol_N) ^ 6`. -/
theorem biCol_randomized_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) *
        (PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ) ^ 6 := by
  let R := PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ
  have hR1 : (1 : ℕ∞) ≤ R := one_le_biCol_rand_ecomplexity hm
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : (1 : ℕ∞) ≤ R ^ 6 := by
      simpa using pow_le_pow_left' hR1 6
    calc ((2 ^ 1 : ℕ) : ℕ∞) ≤ ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) * 1 := by
          rw [mul_one]; exact Nat.cast_le.mpr (by norm_num)
      _ ≤ ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) * R ^ 6 := by gcongr
  have hm2 : 2 ≤ m := by omega
  let n : ℕ := m / 2
  have hn : 1 ≤ n := by omega
  have hred : RectangularReduces (partialCompose (colBoolFn n) ver) (biColFn m) := by
    by_cases heven : m = 2 * n
    · exact heven ▸ colCompose_ver_rectangularReduces_biCol n
    · have hodd : m = 2 * n + 1 := by omega
      exact hodd ▸ (colCompose_ver_rectangularReduces_biCol n).trans (biCol_le_biCol_succ (2 * n))
  have hleR : PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
      Set.univ Set.univ ≤ R :=
    publicCoin_ecomplexity_le_of_rectangularReduces hred
  have h67 : 64 * R + 3 ≤ 67 * R := by
    calc 64 * R + 3 = 64 * R + 3 * 1 := by rw [mul_one]
      _ ≤ 64 * R + 3 * R := by gcongr
      _ = (64 + 3) * R := by rw [add_mul]
      _ = 67 * R := by norm_num
  have hstep : ((2 ^ n : ℕ) : ℕ∞) ≤ ((10 ^ 16 * 67 ^ 3 : ℕ) : ℕ∞) * R ^ 3 := by
    calc ((2 ^ n : ℕ) : ℕ∞)
        ≤ (10 ^ 16 : ℕ) *
            (64 * PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver))
              Set.univ Set.univ + 3) ^ 3 := col_ver_randomized_lower_bound hn
      _ ≤ (10 ^ 16 : ℕ) * (64 * R + 3) ^ 3 := by gcongr
      _ ≤ (10 ^ 16 : ℕ) * (67 * R) ^ 3 := by gcongr
      _ = ((10 ^ 16 * 67 ^ 3 : ℕ) : ℕ∞) * R ^ 3 := by
            rw [mul_pow, ← mul_assoc]; push_cast; rfl
  have hm_le : 2 ^ m ≤ 2 * (2 ^ n) ^ 2 := by
    have hexp : m ≤ 2 * n + 1 := by omega
    calc 2 ^ m ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 * (2 ^ n) ^ 2 := by rw [pow_succ', pow_mul']
  calc ((2 ^ m : ℕ) : ℕ∞)
      ≤ ((2 * (2 ^ n) ^ 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hm_le
    _ = 2 * (((2 ^ n : ℕ) : ℕ∞) ^ 2) := by push_cast; rfl
    _ ≤ 2 * ((((10 ^ 16 * 67 ^ 3 : ℕ) : ℕ∞) * R ^ 3) ^ 2) := by gcongr
    _ = ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) * R ^ 6 := by
          rw [mul_pow, ← pow_mul, ← mul_assoc]; push_cast; rfl

/-- **Theorem 1 (quantum)** (`thm:main`, `collision.tex:170-172`): for every `m ≥ 1`
(`N = 2 ^ (2 * m)`, so `N^{1/2} = 2 ^ m` and `N^{1/12} = (2 ^ m)^{1/6}`),
`Q*_{1/3}(BiCol_N) = Ω(N^{1/12})`, specifically
`2 ^ m ≤ 2 * (10 ^ 16 * 263 ^ 3) ^ 2 * Q*_{1/3}(BiCol_N) ^ 6`. -/
theorem biCol_quantum_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) *
        (QuantumProtocol.ecomplexity (1 / 3) (biColRel m)) ^ 6 := by
  let Q := QuantumProtocol.ecomplexity (1 / 3) (biColRel m)
  have hQ1 : (1 : ℕ∞) ≤ Q := one_le_biCol_quantum_ecomplexity hm
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : (1 : ℕ∞) ≤ Q ^ 6 := by
      simpa using pow_le_pow_left' hQ1 6
    calc ((2 ^ 1 : ℕ) : ℕ∞) ≤ ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) * 1 := by
          rw [mul_one]; exact Nat.cast_le.mpr (by norm_num)
      _ ≤ ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) * Q ^ 6 := by gcongr
  have hm2 : 2 ≤ m := by omega
  let n : ℕ := m / 2
  have hn : 1 ≤ n := by omega
  have hred : RectangularReduces (partialCompose (colBoolFn n) ver) (biColFn m) := by
    by_cases heven : m = 2 * n
    · exact heven ▸ colCompose_ver_rectangularReduces_biCol n
    · have hodd : m = 2 * n + 1 := by omega
      exact hodd ▸ (colCompose_ver_rectangularReduces_biCol n).trans (biCol_le_biCol_succ (2 * n))
  have hleQ : QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose (colBoolFn n) ver)) ≤
      Q :=
    QuantumProtocol.ecomplexity_le_of_rectangularReduces hred
  have h263 : 128 * (Q + 1) + 7 ≤ 263 * Q := by
    calc 128 * (Q + 1) + 7 = 128 * Q + 135 * 1 := by rw [mul_add]; ring
      _ ≤ 128 * Q + 135 * Q := by gcongr
      _ = (128 + 135) * Q := by rw [add_mul]
      _ = 263 * Q := by norm_num
  have hstep : ((2 ^ n : ℕ) : ℕ∞) ≤ ((10 ^ 16 * 263 ^ 3 : ℕ) : ℕ∞) * Q ^ 3 := by
    calc ((2 ^ n : ℕ) : ℕ∞)
        ≤ (10 ^ 16 : ℕ) *
            (128 * (QuantumProtocol.ecomplexity (1 / 3)
              (partialRel (partialCompose (colBoolFn n) ver)) + 1) + 7) ^ 3 :=
          col_ver_quantum_lower_bound hn
      _ ≤ (10 ^ 16 : ℕ) * (128 * (Q + 1) + 7) ^ 3 := by gcongr
      _ ≤ (10 ^ 16 : ℕ) * (263 * Q) ^ 3 := by gcongr
      _ = ((10 ^ 16 * 263 ^ 3 : ℕ) : ℕ∞) * Q ^ 3 := by
            rw [mul_pow, ← mul_assoc]; push_cast; rfl
  have hm_le : 2 ^ m ≤ 2 * (2 ^ n) ^ 2 := by
    have hexp : m ≤ 2 * n + 1 := by omega
    calc 2 ^ m ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 * (2 ^ n) ^ 2 := by rw [pow_succ', pow_mul']
  calc ((2 ^ m : ℕ) : ℕ∞)
      ≤ ((2 * (2 ^ n) ^ 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hm_le
    _ = 2 * (((2 ^ n : ℕ) : ℕ∞) ^ 2) := by push_cast; rfl
    _ ≤ 2 * ((((10 ^ 16 * 263 ^ 3 : ℕ) : ℕ∞) * Q ^ 3) ^ 2) := by gcongr
    _ = ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) * Q ^ 6 := by
          rw [mul_pow, ← pow_mul, ← mul_assoc]; push_cast; rfl

/-! ### Theorem 2 (`thm:search`, `collision.tex:187-189`) -/

/-- **Theorem 2 (randomized)** (`thm:search`, `collision.tex:187-189`): for every `m ≥ 1`
(`N = 2 ^ (2 * m)`), `R_{1/3}(BiPHP^{2N}_N) = Ω(N^{1/12})`. -/
theorem biPHP_randomized_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 * 15 ^ 6 : ℕ) : ℕ∞) *
        (PublicCoin.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) Set.univ Set.univ) ^ 6 := by
  let R := PublicCoin.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m) Set.univ Set.univ
  have hR1 : (1 : ℕ∞) ≤ R := one_le_biPHP_rand_ecomplexity hm
  have h15 : PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ ≤ 15 * R := by
    calc PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ
        ≤ 5 * R + 10 := biCol_rand_le_biPHP m
      _ = 5 * R + 10 * 1 := by rw [mul_one]
      _ ≤ 5 * R + 10 * R := by gcongr
      _ = (5 + 10) * R := by rw [add_mul]
      _ = 15 * R := by norm_num
  calc ((2 ^ m : ℕ) : ℕ∞)
      ≤ ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) *
          (PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ) ^ 6 :=
        biCol_randomized_lower_bound hm
    _ ≤ ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 : ℕ) : ℕ∞) * (15 * R) ^ 6 := by gcongr
    _ = ((2 * (10 ^ 16 * 67 ^ 3) ^ 2 * 15 ^ 6 : ℕ) : ℕ∞) * R ^ 6 := by
          rw [mul_pow (15 : ℕ∞) R 6, ← mul_assoc]
          congr 1

private theorem exp_beats_poly_250 {m : ℕ} (hm : 250 ≤ m) :
    2 * (10 ^ 16 * 263 ^ 3) ^ 2 * (80 * m) ^ 6 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      have hk1 : 63 ≤ k := by omega
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
      have h0 : 1 ≤ k ^ 5 := Nat.one_le_pow 5 k (by omega)
      have hexp : (k + 1) ^ 6 = k ^ 6 + 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 +
          6 * k + 1 := by ring
      have h63 : 63 * k ^ 5 ≤ k ^ 6 := by
        rw [show k ^ 6 = k * k ^ 5 from pow_succ' k 5]
        exact Nat.mul_le_mul_right (k ^ 5) hk1
      omega
    have hmul : (80 * (k + 1)) ^ 6 ≤ 2 * (80 * k) ^ 6 := by
      rw [mul_pow, mul_pow]
      nlinarith [pow_nonneg (show 0 ≤ (80 : ℕ) by omega) 6]
    calc 2 * (10 ^ 16 * 263 ^ 3) ^ 2 * (80 * (k + 1)) ^ 6
        ≤ 2 * (10 ^ 16 * 263 ^ 3) ^ 2 * (2 * (80 * k) ^ 6) := Nat.mul_le_mul_left _ hmul
      _ = 2 * (2 * (10 ^ 16 * 263 ^ 3) ^ 2 * (80 * k) ^ 6) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Theorem 2 (quantum, unconditional at error `1 / 3`)** (`thm:search`, `collision.tex:187-189`):
for every `m ≥ 1` (`N = 2 ^ (2 * m)`), `Q*_{1/3}(BiPHP^{2N}_N) = Ω(N^{1/12})`. -/
theorem biPHP_quantum_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      ((max (2 * (10 ^ 16 * 263 ^ 3) ^ 2 * 90 ^ 6) (2 ^ 250) : ℕ) : ℕ∞) *
        (QuantumProtocol.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m)) ^ 6 := by
  let C1 : ℕ := 2 * (10 ^ 16 * 263 ^ 3) ^ 2
  let C2 : ℕ := max (C1 * 90 ^ 6) (2 ^ 250)
  let Q := QuantumProtocol.ecomplexity (1 / 3) (biPHPRel (2 * 2 ^ (2 * m)) m)
  change ((2 ^ m : ℕ) : ℕ∞) ≤ (C2 : ℕ∞) * Q ^ 6
  by_cases htop : Q = ⊤
  · rw [htop]
    have hC2_pos : (C2 : ℕ∞) ≠ 0 := by
      have : 0 < C2 := lt_of_lt_of_le (by positivity : 0 < 2 ^ 250) (le_max_right _ _)
      exact Nat.cast_ne_zero.mpr (by omega)
    have hpow : (⊤ : ℕ∞) ^ 6 = ⊤ := by simp [pow_succ]
    rw [hpow, ENat.mul_top hC2_pos]
    exact le_top
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hq]
  have hq1_enat : (1 : ℕ∞) ≤ (q : ℕ∞) := hq ▸ one_le_biPHP_quantum_ecomplexity hm
  have hq1 : 1 ≤ q := Nat.cast_le.mp hq1_enat
  have hred : QuantumProtocol.ecomplexity (1 / 3) (biColRel m) ≤ ((45 * q + 40 * m : ℕ) : ℕ∞) := by
    calc QuantumProtocol.ecomplexity (1 / 3) (biColRel m)
        ≤ 5 * Q + (40 * m + 40 : ℕ) := biCol_quantum_le_biPHP_one_third m
      _ = 5 * (q : ℕ∞) + (40 * m + 40 : ℕ) := by rw [← hq]
      _ = ((5 * q + (40 * m + 40) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((45 * q + 40 * m : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
  by_cases hcmp : 40 * m ≤ 45 * q
  · have h90 : QuantumProtocol.ecomplexity (1 / 3) (biColRel m) ≤ ((90 * q : ℕ) : ℕ∞) :=
      hred.trans (Nat.cast_le.mpr (by omega))
    have hlb := biCol_quantum_lower_bound hm
    have hnat : 2 ^ m ≤ C1 * (90 * q) ^ 6 := by
      have h1 : ((2 ^ m : ℕ) : ℕ∞) ≤ ((C1 * (90 * q) ^ 6 : ℕ) : ℕ∞) := by
        calc ((2 ^ m : ℕ) : ℕ∞)
            ≤ (C1 : ℕ∞) * (QuantumProtocol.ecomplexity (1 / 3) (biColRel m)) ^ 6 := hlb
          _ ≤ (C1 : ℕ∞) * (((90 * q : ℕ) : ℕ∞) ^ 6) := by gcongr
          _ = ((C1 * (90 * q) ^ 6 : ℕ) : ℕ∞) := by push_cast; rfl
      exact Nat.cast_le.mp h1
    have hnat2 : 2 ^ m ≤ C2 * q ^ 6 := by
      calc 2 ^ m ≤ C1 * (90 * q) ^ 6 := hnat
        _ = (C1 * 90 ^ 6) * q ^ 6 := by rw [mul_pow, ← mul_assoc]
        _ ≤ C2 * q ^ 6 := Nat.mul_le_mul_right _ (le_max_left _ _)
    calc ((2 ^ m : ℕ) : ℕ∞) ≤ ((C2 * q ^ 6 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat2
      _ = (C2 : ℕ∞) * (q : ℕ∞) ^ 6 := by push_cast; rfl
  · have h80 : QuantumProtocol.ecomplexity (1 / 3) (biColRel m) ≤ ((80 * m : ℕ) : ℕ∞) :=
      hred.trans (Nat.cast_le.mpr (by omega))
    have hlb := biCol_quantum_lower_bound hm
    have hnat : 2 ^ m ≤ C1 * (80 * m) ^ 6 := by
      have h1 : ((2 ^ m : ℕ) : ℕ∞) ≤ ((C1 * (80 * m) ^ 6 : ℕ) : ℕ∞) := by
        calc ((2 ^ m : ℕ) : ℕ∞)
            ≤ (C1 : ℕ∞) * (QuantumProtocol.ecomplexity (1 / 3) (biColRel m)) ^ 6 := hlb
          _ ≤ (C1 : ℕ∞) * (((80 * m : ℕ) : ℕ∞) ^ 6) := by gcongr
          _ = ((C1 * (80 * m) ^ 6 : ℕ) : ℕ∞) := by push_cast; rfl
      exact Nat.cast_le.mp h1
    have hm_lt : m < 250 := by
      by_contra hge
      exact absurd hnat (not_le.mpr (exp_beats_poly_250 (by omega)))
    have hnat2 : 2 ^ m ≤ C2 * q ^ 6 := by
      have h1q : 1 ≤ q ^ 6 := Nat.one_le_pow 6 q (by omega)
      calc 2 ^ m ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ C2 := le_max_right _ _
        _ = C2 * 1 := (mul_one _).symm
        _ ≤ C2 * q ^ 6 := Nat.mul_le_mul_left C2 h1q
    calc ((2 ^ m : ℕ) : ℕ∞) ≤ ((C2 * q ^ 6 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat2
      _ = (C2 : ℕ∞) * (q : ℕ∞) ^ 6 := by push_cast; rfl

/-- **Theorem 2 (quantum, direct `O(q)` form at error `1 / 5`)** (`collision.tex:187-189, 341-359`):
combining Theorem 1 with the pure-`O(q)` error-`1 / 5` reduction
`biCol_quantum_le_biPHP_one_fifth`. -/
theorem biPHP_quantum_lower_bound_one_fifth {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 * 750 ^ 6 : ℕ) : ℕ∞) *
        (QuantumProtocol.ecomplexity (1 / 5) (biPHPRel (2 * 2 ^ (2 * m)) m) + 1) ^ 6 := by
  calc ((2 ^ m : ℕ) : ℕ∞)
      ≤ ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) *
          (QuantumProtocol.ecomplexity (1 / 3) (biColRel m)) ^ 6 :=
        biCol_quantum_lower_bound hm
    _ ≤ ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 : ℕ) : ℕ∞) *
          (750 * (QuantumProtocol.ecomplexity (1 / 5) (biPHPRel (2 * 2 ^ (2 * m)) m) + 1)) ^ 6 := by
        gcongr
        exact biCol_quantum_le_biPHP_one_fifth m
    _ = ((2 * (10 ^ 16 * 263 ^ 3) ^ 2 * 750 ^ 6 : ℕ) : ℕ∞) *
          (QuantumProtocol.ecomplexity (1 / 5) (biPHPRel (2 * 2 ^ (2 * m)) m) + 1) ^ 6 := by
        rw [mul_pow (750 : ℕ∞) _ 6, ← mul_assoc]
        congr 1

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Concrete non-degenerate witness showing `BiCol_4` (`m = 1`) has both 1-to-1 (`false`) and
2-to-1 (`true`) promise instances with disjoint accepted outputs. -/
theorem biCol_nonvacuity_witness :
    ∃ (x₁ x₂ y : Fin (2 ^ (2 * 1)) → BitString 1),
      biColFn 1 x₁ y = some false ∧
      biColFn 1 x₂ y = some true ∧
      biColRel 1 x₁ y false ∧ ¬biColRel 1 x₁ y true ∧
      biColRel 1 x₂ y true ∧ ¬biColRel 1 x₂ y false := by
  obtain ⟨x₁, x₂, y, h1, h2⟩ := exists_biCol_pair_same_bob (m := 1) le_rfl
  refine ⟨x₁, x₂, y, h1, h2, ?_, ?_, ?_, ?_⟩
  · exact (biColRel_of_eq_some_iff h1 false).mpr rfl
  · rw [biColRel_of_eq_some_iff h1]; decide
  · exact (biColRel_of_eq_some_iff h2 true).mpr rfl
  · rw [biColRel_of_eq_some_iff h2]; decide

/-- Concrete non-degenerate witness showing `BiPHP^8_4` (`m = 1`, `2N = 8`) is total and has
non-trivial valid and invalid pairs. -/
theorem biPHP_nonvacuity_witness :
    ∃ (x y : Fin (2 * 2 ^ (2 * 1)) → BitString 1) (p q : Fin 8 × Fin 8),
      biPHPRel (2 * 2 ^ (2 * 1)) 1 x y p ∧ ¬biPHPRel (2 * 2 ^ (2 * 1)) 1 x y q := by
  let x : Fin 8 → BitString 1 := fun _ _ => false
  let y : Fin 8 → BitString 1 := fun _ _ => false
  refine ⟨x, y, (0, 1), (0, 0), ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    rfl
  · rintro ⟨hne, _⟩
    exact hne rfl

/-- Concrete non-degenerate 1-qubit `QuantumProtocol` witness: Alice transmits a 1-bit input
`x : Bool` via a bit-flip unitary on the channel qubit and Bob measures it in the computational
basis with zero error. -/
theorem quantumProtocol_nonvacuity_witness :
    ∃ P : QuantumProtocol Bool Unit Bool,
      P.qubits = 1 ∧ P.Solves 0 (fun x _ z => z = x) := by
  let cnotX (x : Bool) : Matrix (Unit × Bool) (Unit × Bool) ℂ :=
    fun p q => if p.2 = xor q.2 x then 1 else 0
  have hcnot_u : ∀ x : Bool, cnotX x ∈ Matrix.unitaryGroup (Unit × Bool) ℂ := by
    intro x
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    dsimp only [cnotX]
    cases x <;> cases c₁ <;> cases c₂ <;> simp
  let measM (z : Bool) : Matrix (Unit × Bool) (Unit × Bool) ℂ :=
    fun p q => if p = q ∧ p.2 = z then 1 else 0
  let P : QuantumProtocol Bool Unit Bool :=
    { HA := Unit
      HB := Unit
      instFintypeHA := inferInstance
      instFintypeHB := inferInstance
      instDecEqHA := inferInstance
      instDecEqHB := inferInstance
      qubits := 1
      init := WithLp.toLp 2 fun _ => (1 : ℂ)
      init_norm := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp
      speaker _ := false
      aliceU _ x := cnotX x
      bobU _ _ := 1
      aliceU_unitary _ x := hcnot_u x
      bobU_unitary _ _ := (Matrix.unitaryGroup _ ℂ).one_mem
      meas _ := measM
      meas_posSemidef _ z := by
        have heq : measM z = (measM z)ᴴ * measM z := by
          ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
            Fintype.sum_unique, Fintype.sum_bool]
          dsimp only [measM]
          cases z <;> cases c₁ <;> cases c₂ <;> simp
        rw [heq]
        exact Matrix.posSemidef_conjTranspose_mul_self (measM z)
      meas_sum_eq_one _ := by
        rw [Fintype.sum_bool]
        ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
        rw [Matrix.add_apply]
        simp only [Matrix.one_apply, measM]
        cases c₁ <;> cases c₂ <;> simp }
  refine ⟨P, rfl, fun x _ => ?_⟩
  have hfin : ∀ c : Bool, (P.finalState x ()).ofLp ((), (), c) = if c = x then 1 else 0 := by
    intro c
    change ∑ _a' : Unit, ∑ c' : Bool, cnotX x ((), c) ((), c') *
        (if c' = false then (1 : ℂ) else 0) = _
    simp only [Fintype.sum_unique, Fintype.sum_bool, cnotX]
    cases x <;> cases c <;> simp
  have hprob : ∀ z : Bool, P.outProb x () z = if z = x then 1 else 0 := by
    intro z
    rw [QuantumProtocol.outProb_eq_re_sum]
    change (∑ a : Unit, ∑ bc₁ : Unit × Bool, ∑ bc₂ : Unit × Bool,
      star ((P.finalState x ()).ofLp (a, bc₁.1, bc₁.2)) * measM z bc₁ bc₂ *
        (P.finalState x ()).ofLp (a, bc₂.1, bc₂.2)).re = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, hfin, measM]
    cases x <;> cases z <;> simp
  rw [QuantumProtocol.errorProb_eq_sum, Fintype.sum_bool, hprob true, hprob false]
  cases x <;> simp

end Papers.arxiv_2208_00029
