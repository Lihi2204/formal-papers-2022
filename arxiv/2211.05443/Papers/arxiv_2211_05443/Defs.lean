module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic

/-!
# Promised Element Distinctness, Quasi-Johnson Graph, and Algorithm 1

This module defines Problem 1 (`problem:at_most_1`), the quasi-Johnson graph `G`, the local
clique diffusion operators `U_A(θ₁)`, `U_B(θ₂)`, `U_B^{EXT}(θ₂)`, the marking operator `R_T(α)`,
the bitwise-XOR value oracle `O_x`, and the exact quantum value-query implementation of
Algorithm 1 (`alg:main_block`) from Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm
for the promised element distinctness problem* (`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.IsAllDistinct`, `Papers.arxiv_2211_05443.IsUniqueCollidingPair`,
  `Papers.arxiv_2211_05443.HasUniqueCollision`,
  `Papers.arxiv_2211_05443.HasAtMostOneCollision`,
  `Papers.arxiv_2211_05443.PromisedEDOutput`, `Papers.arxiv_2211_05443.IsCorrectOutput`,
  `Papers.arxiv_2211_05443.promisedEDDecision`: Problem 1 specification and decision version.
* `Papers.arxiv_2211_05443.BitWord`, `Papers.arxiv_2211_05443.bitEncode`,
  `Papers.arxiv_2211_05443.xorStep`: bitwise-XOR oracle `O_x |i⟩|b⟩ = |i⟩|b ⊕ x_i⟩` (Eq. (2)).
* `Papers.arxiv_2211_05443.QJVertex`, `Papers.arxiv_2211_05443.quasiJohnsonGraph`:
  quasi-Johnson graph `G` on `V = {(S, y) : |S| = r, y ∈ [N] \ S}` (Section 2.1).
* `Papers.arxiv_2211_05443.ketA`, `Papers.arxiv_2211_05443.ketB`,
  `Papers.arxiv_2211_05443.psiZero`, `Papers.arxiv_2211_05443.walkUA`,
  `Papers.arxiv_2211_05443.walkUB`, `Papers.arxiv_2211_05443.walkStep`,
  `Papers.arxiv_2211_05443.markOp`: first-register staggered quantum walk operators.
* `Papers.arxiv_2211_05443.WalkWork`, `Papers.arxiv_2211_05443.WalkState`,
  `Papers.arxiv_2211_05443.syncedState`, `Papers.arxiv_2211_05443.extUB`,
  `Papers.arxiv_2211_05443.extMarkOp`, `Papers.arxiv_2211_05443.walkReadout`,
  `Papers.arxiv_2211_05443.alg1Unitaries`: full two-register oracle implementation of
  Algorithm 1 (`alg:main_block`).
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Cslib.Quantum

/-! ### Problem 1: Promised Element Distinctness (`problem:at_most_1`) -/

/-- The input string `x : Fin N → Fin M` has all distinct elements. -/
@[expose] def IsAllDistinct {N M : ℕ} (x : Fin N → Fin M) : Prop :=
  Function.Injective x

/-- `(i, j)` (with `i < j`) is the unique colliding pair of `x`. -/
@[expose] def IsUniqueCollidingPair {N M : ℕ} (x : Fin N → Fin M) (i j : Fin N) : Prop :=
  i < j ∧ x i = x j ∧ ∀ a b : Fin N, a < b → x a = x b → a = i ∧ b = j

/-- The input string `x` contains exactly one colliding pair. -/
@[expose] def HasUniqueCollision {N M : ℕ} (x : Fin N → Fin M) : Prop :=
  ∃ i j : Fin N, IsUniqueCollidingPair x i j

/-- Promise of Problem 1 (`problem:at_most_1`): `x` has either all distinct elements or exactly
one colliding pair. -/
@[expose] def HasAtMostOneCollision {N M : ℕ} (x : Fin N → Fin M) : Prop :=
  IsAllDistinct x ∨ HasUniqueCollision x

/-- Output alphabet for Problem 1: either `some ⟨(i, j), hij⟩` (indices `i < j` of the colliding
pair) or `none` ("all distinct"). -/
abbrev PromisedEDOutput (N : ℕ) := Option { p : Fin N × Fin N // p.1 < p.2 }

/-- Correctness predicate for an output of Problem 1 on input `x`. -/
@[expose] def IsCorrectOutput {N M : ℕ} (x : Fin N → Fin M) : PromisedEDOutput N → Prop
  | none => IsAllDistinct x
  | some p => IsUniqueCollidingPair x p.1.1 p.1.2

/-- Decision version of Problem 1 (Section 3.4): `true` iff `x` contains a colliding pair. -/
noncomputable def promisedEDDecision {N M : ℕ} (x : Fin N → Fin M) : Bool :=
  by classical exact decide (¬ Function.Injective x)

/-- On inputs satisfying the promise, `promisedEDDecision x = false` iff `x` is all distinct. -/
theorem promisedEDDecision_eq_false_iff {N M : ℕ} {x : Fin N → Fin M} :
    promisedEDDecision x = false ↔ IsAllDistinct x := by
  classical
  simp [promisedEDDecision, IsAllDistinct]

/-- On inputs satisfying the promise, `promisedEDDecision x = true` iff `x` has a unique
colliding pair. -/
theorem promisedEDDecision_eq_true_iff {N M : ℕ} {x : Fin N → Fin M}
    (hx : HasAtMostOneCollision x) :
    promisedEDDecision x = true ↔ HasUniqueCollision x := by
  classical
  simp only [promisedEDDecision, decide_eq_true_eq]
  constructor
  · intro hni
    rcases hx with hinj | hcoll
    · exact (hni hinj).elim
    · exact hcoll
  · rintro ⟨i, j, hij, heq, _⟩ hinj
    exact hij.ne (hinj heq)

/-! ### Bitwise-XOR Index Oracle (Eq. (2)) -/

/-- An `m`-qubit computational basis word `(Fin m → ZMod 2)` equipped with bitwise XOR `+`. -/
abbrev BitWord (m : ℕ) := Fin m → ZMod 2

/-- Binary encoding of an element `a : Fin M` into an `m`-bit word. -/
@[expose] def bitEncode (m : ℕ) {M : ℕ} (a : Fin M) : BitWord m :=
  fun k ↦ if a.val.testBit k.val then 1 else 0

/-- Bitwise XOR on `BitWord m` is self-inverse (`b ⊕ b = 0`). -/
theorem bitWord_add_self {m : ℕ} (b : BitWord m) : b + b = 0 := by
  ext k
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize b k = z
  fin_cases z <;> decide

/-- When `M ≤ 2 ^ m`, `bitEncode m : Fin M → BitWord m` is injective. -/
theorem bitEncode_injective {m M : ℕ} (hM : M ≤ 2 ^ m) :
    Function.Injective (bitEncode m (M := M)) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · have h := congrFun hab ⟨k, hk⟩
    simp only [bitEncode] at h
    cases ha : a.val.testBit k <;> cases hb : b.val.testBit k <;> simp_all
  · have hlt_a : a.val < 2 ^ k :=
      lt_of_lt_of_le (lt_of_lt_of_le a.isLt hM) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlt_b : b.val < 2 ^ k :=
      lt_of_lt_of_le (lt_of_lt_of_le b.isLt hM) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_a, Nat.testBit_lt_two_pow hlt_b]

/-- Bitwise-XOR unitary step `|b⟩ ↦ |b ⊕ bitEncode m a⟩` on `m` qubits (Eq. (2)). -/
noncomputable def xorStep (m M : ℕ) (a : Fin M) :
    EuclideanSpace ℂ (BitWord m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitWord m) :=
  addStep (bitEncode m a)

/-- Coordinate formula for `xorStep`: bitwise XOR with `bitEncode m a`. -/
theorem xorStep_apply (m M : ℕ) (a : Fin M) (φ : EuclideanSpace ℂ (BitWord m)) (b : BitWord m) :
    (xorStep m M a φ).ofLp b = φ.ofLp (b + bitEncode m a) := by
  simp only [xorStep, addStep_apply]
  have hsub : b - bitEncode m a = b + bitEncode m a := by
    rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (bitWord_add_self _)]
  rw [hsub]

/-- The bitwise-XOR step is an involution (`O_x^2 = I`, Eq. (2)). -/
theorem xorStep_involutive (m M : ℕ) (a : Fin M) (φ : EuclideanSpace ℂ (BitWord m)) :
    xorStep m M a (xorStep m M a φ) = φ := by
  ext b
  simp only [xorStep, addStep_apply]
  have hneg : ∀ w : BitWord m, -w = w := fun w ↦ neg_eq_iff_add_eq_zero.mpr (bitWord_add_self w)
  have hb : b - bitEncode m a - bitEncode m a = b := by
    rw [sub_eq_add_neg, sub_eq_add_neg, hneg, add_assoc, bitWord_add_self, add_zero]
  rw [hb]

/-! ### Quasi-Johnson Graph `G` (Section 2.1) -/

/-- A vertex `(S, y)` of the quasi-Johnson graph `G`: an `r`-element subset `S ⊆ Fin N` together
with an element `y ∈ Fin N \ S`. -/
@[ext] structure QJVertex (N r : ℕ) where
  /-- The `r`-element subset `S ⊆ Fin N`. -/
  subset : Finset (Fin N)
  /-- Cardinality proof `|S| = r`. -/
  card_subset : subset.card = r
  /-- The outside index `y ∈ Fin N \ S`. -/
  elem : Fin N
  /-- Proof that `y ∉ S`. -/
  elem_notMem : elem ∉ subset
  deriving DecidableEq

/-- An `r`-element subset of `Fin N`. -/
abbrev RSubset (N r : ℕ) := { S : Finset (Fin N) // S.card = r }

/-- An `(r + 1)`-element subset of `Fin N`, indexing the cliques `B_{[S, y]}`. -/
abbrev RPlusOneSubset (N r : ℕ) := { T : Finset (Fin N) // T.card = r + 1 }

/-- Equivalence between `QJVertex N r` and the sigma type `Σ S : RSubset N r, { y // y ∉ S.1 }`. -/
def qjVertexEquivSigma (N r : ℕ) :
    QJVertex N r ≃ Σ S : RSubset N r, { y : Fin N // y ∉ S.1 } where
  toFun v := ⟨⟨v.subset, v.card_subset⟩, ⟨v.elem, v.elem_notMem⟩⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeQJVertex (N r : ℕ) : Fintype (QJVertex N r) :=
  Fintype.ofEquiv _ (qjVertexEquivSigma N r).symm

/-- The augmented `(r + 1)`-element subset `S ∪ {y}` of a vertex `(S, y)`. -/
def QJVertex.augmented {N r : ℕ} (v : QJVertex N r) : RPlusOneSubset N r :=
  ⟨insert v.elem v.subset, by rw [card_insert_of_notMem v.elem_notMem, v.card_subset]⟩

/-- The `r`-element subset of a vertex `(S, y)` as an `RSubset N r`. -/
def QJVertex.rSubset {N r : ℕ} (v : QJVertex N r) : RSubset N r :=
  ⟨v.subset, v.card_subset⟩

/-- Number of vertices of the quasi-Johnson graph `G`: `|V| = C(N, r) * (N - r)`. -/
theorem card_qjVertex (N r : ℕ) : Fintype.card (QJVertex N r) = N.choose r * (N - r) := by
  rw [Fintype.card_congr (qjVertexEquivSigma N r), Fintype.card_sigma]
  have hfiber : ∀ S : RSubset N r, Fintype.card { y : Fin N // y ∉ S.1 } = N - r := by
    intro S
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, S.2]
  simp_rw [hfiber, sum_const, smul_eq_mul]
  have hpow : Fintype.card (RSubset N r) = N.choose r := by
    have heq : (univ.filter (fun S : Finset (Fin N) ↦ S.card = r)) = powersetCard r univ := by
      ext S; simp [mem_powersetCard]
    rw [Fintype.card_subtype, heq, card_powersetCard, card_univ, Fintype.card_fin]
  rw [card_univ, hpow]

/-- The quasi-Johnson graph `G` (Section 2.1): two distinct vertices `(S, y)` and `(S', y')` are
adjacent iff `S = S'` or `S ∪ {y} = S' ∪ {y'}`. -/
def quasiJohnsonGraph (N r : ℕ) : SimpleGraph (QJVertex N r) where
  Adj v w := v ≠ w ∧ (v.subset = w.subset ∨ insert v.elem v.subset = insert w.elem w.subset)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-! ### Clique States and Local Diffusion Operators (Section 2.1, Eqs. (3)–(5)) -/

/-- Equal-superposition clique state `|A_S⟩` (Eq. (3), `eq:As`). -/
noncomputable def ketA {N r : ℕ} (S : RSubset N r) : EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun v ↦
    if v.subset = S.1 then ((Real.sqrt (N - r : ℝ))⁻¹ : ℝ) else 0

/-- Equal-superposition clique state `|B_T⟩` for `T = S ∪ {y}` (Eq. (5)). -/
noncomputable def ketB {N r : ℕ} (T : RPlusOneSubset N r) : EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun v ↦
    if insert v.elem v.subset = T.1 then ((Real.sqrt (r + 1 : ℝ))⁻¹ : ℝ) else 0

/-- Uniform initial state `|ψ₀⟩` over all vertices of `G` (Section 2.1). -/
noncomputable def psiZero (N r : ℕ) : EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun _ ↦ ((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ)

/-- Coordinate formula for `psiZero`. -/
theorem psiZero_apply (N r : ℕ) (v : QJVertex N r) :
    (psiZero N r).ofLp v = ((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ) := by
  simp [psiZero]

/-- Orthogonal projection `Π_A = ∑_S |A_S⟩⟨A_S|` onto the `A`-clique equal superpositions. -/
noncomputable def projA (N r : ℕ) (φ : EuclideanSpace ℂ (QJVertex N r)) :
    EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun v ↦
    ((N - r : ℝ)⁻¹ : ℂ) * ∑ w : QJVertex N r with w.subset = v.subset, φ.ofLp w

/-- Coordinate formula for `projA`. -/
theorem projA_apply (N r : ℕ) (φ : EuclideanSpace ℂ (QJVertex N r)) (v : QJVertex N r) :
    (projA N r φ).ofLp v =
      ((N - r : ℝ)⁻¹ : ℂ) * ∑ w : QJVertex N r with w.subset = v.subset, φ.ofLp w := by
  simp [projA]

/-- Orthogonal projection `Π_B = ∑_T |B_T⟩⟨B_T|` onto the `B`-clique equal superpositions. -/
noncomputable def projB (N r : ℕ) (φ : EuclideanSpace ℂ (QJVertex N r)) :
    EuclideanSpace ℂ (QJVertex N r) :=
  WithLp.toLp 2 fun v ↦
    ((r + 1 : ℝ)⁻¹ : ℂ) *
      ∑ w : QJVertex N r with insert w.elem w.subset = insert v.elem v.subset, φ.ofLp w

/-- Coordinate formula for `projB`. -/
theorem projB_apply (N r : ℕ) (φ : EuclideanSpace ℂ (QJVertex N r)) (v : QJVertex N r) :
    (projB N r φ).ofLp v =
      ((r + 1 : ℝ)⁻¹ : ℂ) *
        ∑ w : QJVertex N r with insert w.elem w.subset = insert v.elem v.subset, φ.ofLp w := by
  simp [projB]

/-- Each `A`-clique `{w | w.subset = S}` has cardinality `N - r`. -/
theorem card_cliqueA {N r : ℕ} (S : RSubset N r) :
    (univ.filter fun w : QJVertex N r ↦ w.subset = S.1).card = N - r := by
  have heq : (univ.filter fun w : QJVertex N r ↦ w.subset = S.1).card =
      Fintype.card { y : Fin N // y ∉ S.1 } := by
    refine Finset.card_bij (fun w _ ↦ ⟨w.elem, ?_⟩) ?_ ?_ ?_
    · rename_i hw; simp only [mem_filter, mem_univ, true_and] at hw; rw [← hw]; exact w.elem_notMem
    · intro _ _; exact mem_univ _
    · intro w₁ hw₁ w₂ hw₂ h
      simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
      exact QJVertex.ext (hw₁.trans hw₂.symm) (congrArg Subtype.val h)
    · intro ⟨y, hy⟩ _
      exact ⟨⟨S.1, S.2, y, hy⟩, by simp, rfl⟩
  rw [heq, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, S.2]

/-- Each `B`-clique `{w | insert w.elem w.subset = T}` has cardinality `r + 1`. -/
theorem card_cliqueB {N r : ℕ} (T : RPlusOneSubset N r) :
    (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1).card = r + 1 := by
  have heq : (univ.filter fun w : QJVertex N r ↦ insert w.elem w.subset = T.1).card =
      Fintype.card { y : Fin N // y ∈ T.1 } := by
    refine Finset.card_bij (fun w _ ↦ ⟨w.elem, ?_⟩) ?_ ?_ ?_
    · rename_i hw; simp only [mem_filter, mem_univ, true_and] at hw
      rw [← hw]; exact mem_insert_self _ _
    · intro _ _; exact mem_univ _
    · intro w₁ hw₁ w₂ hw₂ h
      simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
      have helem : w₁.elem = w₂.elem := congrArg Subtype.val h
      have hsub : w₁.subset = w₂.subset := by
        have h1 : w₁.subset = (insert w₁.elem w₁.subset).erase w₁.elem :=
          (erase_insert w₁.elem_notMem).symm
        have h2 : w₂.subset = (insert w₂.elem w₂.subset).erase w₂.elem :=
          (erase_insert w₂.elem_notMem).symm
        rw [h1, h2, hw₁, hw₂, helem]
      exact QJVertex.ext hsub helem
    · intro ⟨y, hy⟩ _
      have hcard : (T.1.erase y).card = r := by
        rw [card_erase_of_mem hy, T.2]; omega
      exact ⟨⟨T.1.erase y, hcard, y, notMem_erase y T.1⟩,
        by simp [insert_erase hy], rfl⟩
  rw [heq, Fintype.card_coe, T.2]

private lemma proj_phase_norm_sq {ι : Type*} [Fintype ι]
    (π : ι → ι → Prop) [DecidableRel π]
    (hsym : ∀ i j, π i j → π j i) (htrans : ∀ i j k, π i j → π j k → π i k)
    (d : ℕ) (hd : 0 < d) (hcard : ∀ i, (univ.filter fun j ↦ π i j).card = d)
    (θ : ℝ) (φ : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 fun i ↦
        φ.ofLp i - (1 - Complex.exp (Complex.I * θ)) *
          (((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, φ.ofLp j) : EuclideanSpace ℂ ι)‖ ^ 2 =
      ‖φ‖ ^ 2 := by
  classical
  set α : ℂ := 1 - Complex.exp (Complex.I * θ)
  have hα : α + starRingEnd ℂ α = α * starRingEnd ℂ α := by
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) := by
      rw [← Complex.exp_conj]; simp
    have hmul : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    dsimp only [α]
    rw [map_sub, map_one, hconj]
    linear_combination -hmul
  set P : ι → ℂ := fun i ↦ ((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, φ.ofLp j
  have hP_const : ∀ i j, π i j → P j = P i := by
    intro i j hij
    dsimp only [P]
    congr 1
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hjk ↦ htrans i j k hij hjk, fun hik ↦ htrans j i k (hsym i j hij) hik⟩
  have hsumP_eq : ∑ i : ι, starRingEnd ℂ (φ.ofLp i) * P i = ∑ i : ι, starRingEnd ℂ (P i) * P i := by
    have h1 : ∀ i : ι, (d : ℂ) * (starRingEnd ℂ (P i) * P i) =
        ∑ j with π i j, starRingEnd ℂ (φ.ofLp j) * P j := by
      intro i
      have hsub : ∑ j with π i j, starRingEnd ℂ (φ.ofLp j) * P j =
          (∑ j with π i j, starRingEnd ℂ (φ.ofLp j)) * P i := by
        rw [sum_mul]
        exact sum_congr rfl fun j hj ↦ by
          rw [mem_filter] at hj; rw [hP_const i j hj.2]
      rw [hsub]
      dsimp only [P]
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, Complex.ofReal_natCast]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd_ne]
    have hsum1 : ∑ i : ι, (d : ℂ) * (starRingEnd ℂ (P i) * P i) =
        ∑ i : ι, ∑ j with π i j, starRingEnd ℂ (φ.ofLp j) * P j :=
      sum_congr rfl fun i _ ↦ h1 i
    have hswap : ∑ i : ι, ∑ j with π i j, starRingEnd ℂ (φ.ofLp j) * P j =
        ∑ j : ι, (d : ℂ) * (starRingEnd ℂ (φ.ofLp j) * P j) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_filter]
      have hfilt : (univ.filter fun i ↦ π i j) = univ.filter fun i ↦ π j i := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        exact ⟨hsym i j, hsym j i⟩
      rw [hfilt, sum_const, hcard j, nsmul_eq_mul]
    rw [← mul_sum, hswap, ← mul_sum] at hsum1
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hsum1).symm
  -- Compute norm_sq via ∑ ‖z‖^2 = (∑ star z * z).re!
  have hnorm_re : ∀ ψ : EuclideanSpace ℂ ι,
      (‖ψ‖ ^ 2 : ℝ) = (∑ i : ι, starRingEnd ℂ (ψ.ofLp i) * ψ.ofLp i).re := by
    intro ψ
    rw [EuclideanSpace.norm_sq_eq, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h := Complex.mul_conj (ψ.ofLp i)
    rw [mul_comm] at h
    rw [h, Complex.ofReal_re]
    exact (Complex.normSq_eq_norm_sq (ψ.ofLp i)).symm
  rw [hnorm_re, hnorm_re]
  congr 1
  have hexp : ∑ i : ι, starRingEnd ℂ (φ.ofLp i - α * P i) * (φ.ofLp i - α * P i) =
      (∑ i : ι, starRingEnd ℂ (φ.ofLp i) * φ.ofLp i) -
      α * (∑ i : ι, starRingEnd ℂ (φ.ofLp i) * P i) -
      starRingEnd ℂ α * (∑ i : ι, starRingEnd ℂ (P i) * φ.ofLp i) +
      (α * starRingEnd ℂ α) * (∑ i : ι, starRingEnd ℂ (P i) * P i) := by
    simp only [map_sub, map_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  have hsumP_conj : ∑ i : ι, starRingEnd ℂ (P i) * φ.ofLp i =
      ∑ i : ι, starRingEnd ℂ (P i) * P i := by
    have h := congrArg (starRingEnd ℂ) hsumP_eq
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h
    convert h using 1
    · exact sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsumP_eq, hsumP_conj]
  linear_combination -(∑ i : ι, starRingEnd ℂ (P i) * P i) * hα

private lemma proj_phase_comp {ι : Type*} [Fintype ι]
    (π : ι → ι → Prop) [DecidableRel π]
    (hsym : ∀ i j, π i j → π j i) (htrans : ∀ i j k, π i j → π j k → π i k)
    (d : ℕ) (hd : 0 < d) (hcard : ∀ i, (univ.filter fun j ↦ π i j).card = d)
    (θ₁ θ₂ : ℝ) (φ : EuclideanSpace ℂ ι) :
    let F (θ : ℝ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 fun i ↦
        ψ.ofLp i - (1 - Complex.exp (Complex.I * θ)) *
          (((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, ψ.ofLp j)
    F θ₁ (F θ₂ φ) = F (θ₁ + θ₂) φ := by
  classical
  intro F
  set P : ι → ℂ := fun i ↦ ((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, φ.ofLp j
  have hP_const : ∀ i j, π i j → P j = P i := by
    intro i j hij
    dsimp only [P]
    congr 1
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hjk ↦ htrans i j k hij hjk, fun hik ↦ htrans j i k (hsym i j hij) hik⟩
  have hP_idemp : ∀ i, ((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, P j = P i := by
    intro i
    have hs : ∑ j with π i j, P j = (d : ℂ) * P i := by
      calc ∑ j with π i j, P j = ∑ j with π i j, P i :=
              sum_congr rfl fun j hj ↦ hP_const i j (mem_filter.mp hj).2
        _ = (d : ℂ) * P i := by rw [sum_const, hcard i, nsmul_eq_mul]
    rw [hs, Complex.ofReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul]
  ext i
  dsimp only [F]
  have hsum : ∑ j with π i j, (φ.ofLp j - (1 - Complex.exp (Complex.I * θ₂)) * P j) =
      (∑ j with π i j, φ.ofLp j) - (1 - Complex.exp (Complex.I * θ₂)) * ∑ j with π i j, P j := by
    rw [sum_sub_distrib, ← mul_sum]
  rw [hsum, mul_sub]
  have hrearr : ((d : ℝ)⁻¹ : ℂ) * ((1 - Complex.exp (Complex.I * θ₂)) * ∑ j with π i j, P j) =
      (1 - Complex.exp (Complex.I * θ₂)) * (((d : ℝ)⁻¹ : ℂ) * ∑ j with π i j, P j) := by ring
  rw [hrearr, hP_idemp i]
  have hexp : Complex.exp (Complex.I * (θ₁ + θ₂ : ℝ)) =
      Complex.exp (Complex.I * θ₁) * Complex.exp (Complex.I * θ₂) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [hexp]
  dsimp only [P]
  ring

/-- Local diffusion operator `U_A(θ₁) = I - (1 - e^{i θ₁}) Π_A` on `QJVertex N r` (Eq. (3)). -/
noncomputable def walkUA {N r : ℕ} (hr : r < N) (θ₁ : ℝ) :
    EuclideanSpace ℂ (QJVertex N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QJVertex N r) where
  toFun φ := φ - (1 - Complex.exp (Complex.I * θ₁)) • projA N r φ
  invFun φ := φ - (1 - Complex.exp (Complex.I * (-θ₁))) • projA N r φ
  map_add' φ₁ φ₂ := by
    ext v; simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
      PiLp.smul_apply, smul_eq_mul, projA, sum_add_distrib]; ring
  map_smul' c φ := by
    ext v; simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, projA, ← mul_sum]; ring
  left_inv φ := by
    have h := proj_phase_comp (fun v w : QJVertex N r ↦ w.subset = v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (N - r) (Nat.sub_pos_of_lt hr) (fun v ↦ card_cliqueA v.rSubset) (-θ₁) θ₁ φ
    have hstep : ∀ ψ : EuclideanSpace ℂ (QJVertex N r), ∀ θ : ℝ,
        ψ - (1 - Complex.exp (Complex.I * θ)) • projA N r ψ =
          WithLp.toLp 2 fun v ↦ ψ.ofLp v - (1 - Complex.exp (Complex.I * θ)) *
            ((((N - r : ℕ) : ℝ)⁻¹ : ℂ) * ∑ w with w.subset = v.subset, ψ.ofLp w) := by
      intro ψ θ; ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projA,
        Nat.cast_sub hr.le]
    dsimp only
    rw [← Complex.ofReal_neg, hstep, hstep]
    simpa [neg_add_cancel] using h
  right_inv φ := by
    have h := proj_phase_comp (fun v w : QJVertex N r ↦ w.subset = v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (N - r) (Nat.sub_pos_of_lt hr) (fun v ↦ card_cliqueA v.rSubset) θ₁ (-θ₁) φ
    have hstep : ∀ ψ : EuclideanSpace ℂ (QJVertex N r), ∀ θ : ℝ,
        ψ - (1 - Complex.exp (Complex.I * θ)) • projA N r ψ =
          WithLp.toLp 2 fun v ↦ ψ.ofLp v - (1 - Complex.exp (Complex.I * θ)) *
            ((((N - r : ℕ) : ℝ)⁻¹ : ℂ) * ∑ w with w.subset = v.subset, ψ.ofLp w) := by
      intro ψ θ; ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projA,
        Nat.cast_sub hr.le]
    dsimp only
    rw [← Complex.ofReal_neg, hstep, hstep]
    simpa [add_neg_cancel] using h
  norm_map' φ := by
    have hsq := proj_phase_norm_sq (fun v w : QJVertex N r ↦ w.subset = v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (N - r) (Nat.sub_pos_of_lt hr) (fun v ↦ card_cliqueA v.rSubset) θ₁ φ
    have heq : φ - (1 - Complex.exp (Complex.I * θ₁)) • projA N r φ =
        WithLp.toLp 2 fun v ↦ φ.ofLp v - (1 - Complex.exp (Complex.I * θ₁)) *
          ((((N - r : ℕ) : ℝ)⁻¹ : ℂ) * ∑ w with w.subset = v.subset, φ.ofLp w) := by
      ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projA,
        Nat.cast_sub hr.le]
    change ‖φ - (1 - Complex.exp (Complex.I * θ₁)) • projA N r φ‖ = ‖φ‖
    rw [heq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `walkUA`. -/
theorem walkUA_apply {N r : ℕ} (hr : r < N) (θ₁ : ℝ)
    (φ : EuclideanSpace ℂ (QJVertex N r)) (v : QJVertex N r) :
    (walkUA hr θ₁ φ).ofLp v =
      φ.ofLp v - (1 - Complex.exp (Complex.I * θ₁)) * (projA N r φ).ofLp v := by
  simp [walkUA]

/-- Local diffusion operator `U_B(θ₂) = I - (1 - e^{i θ₂}) Π_B` on `QJVertex N r` (Eq. (5)). -/
noncomputable def walkUB (N r : ℕ) (θ₂ : ℝ) :
    EuclideanSpace ℂ (QJVertex N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QJVertex N r) where
  toFun φ := φ - (1 - Complex.exp (Complex.I * θ₂)) • projB N r φ
  invFun φ := φ - (1 - Complex.exp (Complex.I * (-θ₂))) • projB N r φ
  map_add' φ₁ φ₂ := by
    ext v; simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
      PiLp.smul_apply, smul_eq_mul, projB, sum_add_distrib]; ring
  map_smul' c φ := by
    ext v; simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, projB, ← mul_sum]; ring
  left_inv φ := by
    have h := proj_phase_comp
      (fun v w : QJVertex N r ↦ insert w.elem w.subset = insert v.elem v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (r + 1) (Nat.succ_pos r) (fun v ↦ card_cliqueB v.augmented) (-θ₂) θ₂ φ
    have hstep : ∀ ψ : EuclideanSpace ℂ (QJVertex N r), ∀ θ : ℝ,
        ψ - (1 - Complex.exp (Complex.I * θ)) • projB N r ψ =
          WithLp.toLp 2 fun v ↦ ψ.ofLp v - (1 - Complex.exp (Complex.I * θ)) *
            ((((r + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
              ∑ w with insert w.elem w.subset = insert v.elem v.subset, ψ.ofLp w) := by
      intro ψ θ; ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projB,
        Nat.cast_add, Nat.cast_one]
    dsimp only
    rw [← Complex.ofReal_neg, hstep, hstep]
    simpa [neg_add_cancel] using h
  right_inv φ := by
    have h := proj_phase_comp
      (fun v w : QJVertex N r ↦ insert w.elem w.subset = insert v.elem v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (r + 1) (Nat.succ_pos r) (fun v ↦ card_cliqueB v.augmented) θ₂ (-θ₂) φ
    have hstep : ∀ ψ : EuclideanSpace ℂ (QJVertex N r), ∀ θ : ℝ,
        ψ - (1 - Complex.exp (Complex.I * θ)) • projB N r ψ =
          WithLp.toLp 2 fun v ↦ ψ.ofLp v - (1 - Complex.exp (Complex.I * θ)) *
            ((((r + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
              ∑ w with insert w.elem w.subset = insert v.elem v.subset, ψ.ofLp w) := by
      intro ψ θ; ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projB,
        Nat.cast_add, Nat.cast_one]
    dsimp only
    rw [← Complex.ofReal_neg, hstep, hstep]
    simpa [add_neg_cancel] using h
  norm_map' φ := by
    have hsq := proj_phase_norm_sq
      (fun v w : QJVertex N r ↦ insert w.elem w.subset = insert v.elem v.subset)
      (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h2.trans h1)
      (r + 1) (Nat.succ_pos r) (fun v ↦ card_cliqueB v.augmented) θ₂ φ
    have heq : φ - (1 - Complex.exp (Complex.I * θ₂)) • projB N r φ =
        WithLp.toLp 2 fun v ↦ φ.ofLp v - (1 - Complex.exp (Complex.I * θ₂)) *
          ((((r + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
            ∑ w with insert w.elem w.subset = insert v.elem v.subset, φ.ofLp w) := by
      ext v
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, projB,
        Nat.cast_add, Nat.cast_one]
    change ‖φ - (1 - Complex.exp (Complex.I * θ₂)) • projB N r φ‖ = ‖φ‖
    rw [heq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `walkUB`. -/
theorem walkUB_apply (N r : ℕ) (θ₂ : ℝ)
    (φ : EuclideanSpace ℂ (QJVertex N r)) (v : QJVertex N r) :
    (walkUB N r θ₂ φ).ofLp v =
      φ.ofLp v - (1 - Complex.exp (Complex.I * θ₂)) * (projB N r φ).ofLp v := by
  simp [walkUB]

/-- One step of the staggered quantum walk `u = U_B(θ₂) U_A(θ₁)` on `QJVertex N r`. -/
@[expose] noncomputable def walkStep {N r : ℕ} (hr : r < N) (θ₁ θ₂ : ℝ) :
    EuclideanSpace ℂ (QJVertex N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QJVertex N r) :=
  (walkUA hr θ₁).trans (walkUB N r θ₂)

/-- Action of `walkStep` as `walkUB` after `walkUA`. -/
theorem walkStep_apply {N r : ℕ} (hr : r < N) (θ₁ θ₂ : ℝ)
    (φ : EuclideanSpace ℂ (QJVertex N r)) :
    walkStep hr θ₁ θ₂ φ = walkUB N r θ₂ (walkUA hr θ₁ φ) := by
  simp [walkStep]

/-- Predicate that a subset `S ⊆ Fin N` contains a colliding pair of `x`. -/
@[expose] def hasCollisionOnSubset {N M : ℕ} (x : Fin N → Fin M) (S : Finset (Fin N)) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ x i = x j

instance instDecidableHasCollisionOnSubset {N M : ℕ} (x : Fin N → Fin M) (S : Finset (Fin N)) :
    Decidable (hasCollisionOnSubset x S) := by
  unfold hasCollisionOnSubset
  infer_instance

/-- First-register marking operator `R_T(α)` (Section 2.1): multiplies `|S, y⟩` by `e^{i α}`
when `S` contains a colliding pair of `x`. -/
noncomputable def markOp {N r M : ℕ} (x : Fin N → Fin M) (α : ℝ) :
    EuclideanSpace ℂ (QJVertex N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QJVertex N r) where
  toFun φ := WithLp.toLp 2 fun v ↦
    (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) * φ.ofLp v
  invFun φ := WithLp.toLp 2 fun v ↦
    (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * (-α)) else 1) * φ.ofLp v
  map_add' φ₁ φ₂ := by ext v; simp [mul_add]
  map_smul' c φ := by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv φ := by
    ext v
    change (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * (-α)) else 1) *
        ((if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) *
          φ.ofLp v) = φ.ofLp v
    split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]; simp
    · simp
  right_inv φ := by
    ext v
    change (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) *
        ((if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * (-α)) else 1) *
          φ.ofLp v) = φ.ofLp v
    split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]; simp
    · simp
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun v ↦
        (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) *
          φ.ofLp v : EuclideanSpace ℂ (QJVertex N r))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun v _ ↦ ?_
      change ‖(if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) *
          φ.ofLp v‖ ^ 2 = ‖φ.ofLp v‖ ^ 2
      split_ifs
      · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      · rw [one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `markOp`. -/
theorem markOp_apply {N r M : ℕ} (x : Fin N → Fin M) (α : ℝ)
    (φ : EuclideanSpace ℂ (QJVertex N r)) (v : QJVertex N r) :
    (markOp x α φ).ofLp v =
      (if hasCollisionOnSubset x v.subset then Complex.exp (Complex.I * α) else 1) * φ.ofLp v := by
  simp [markOp]

/-! ### Full Two-Register Oracle Implementation of Algorithm 1 (`alg:main_block`) -/

/-- Workspace register of Algorithm 1: vertex `(S, y)` paired with `r` stored value slots
`(x'_1, ..., x'_r)` corresponding to the ascending index sequence of `S`. -/
abbrev WalkWork (N r m : ℕ) := QJVertex N r × (Fin r → BitWord m)

/-- Full quantum state space of Algorithm 1 in `Cslib.Quantum.ValueState`: query index `Fin N`,
answer / `(r+1)`-th slot `BitWord m`, and workspace `WalkWork N r m`. -/
abbrev WalkState (N r m : ℕ) := ValueState (Fin N) (BitWord m) (WalkWork N r m)

/-- The `k`-th index in ascending order of the `r`-element subset `v.subset`. -/
@[expose] def sortedElem {N r : ℕ} (v : QJVertex N r) (k : Fin r) : Fin N :=
  v.subset.orderEmbOfFin v.card_subset k

/-- `sortedElem` depends only on the `r`-element subset `v.subset`. -/
theorem sortedElem_congr {N r : ℕ} {v w : QJVertex N r} (hsub : v.subset = w.subset) (k : Fin r) :
    sortedElem v k = sortedElem w k := by
  simp only [sortedElem, hsub]

/-- Synchronized two-register embedding of a first-register state `φ` on input `x`:
`|S, y⟩ ↦ |0⟩|0⟩|S, y⟩|x_{i_1}, ..., x_{i_r}⟩`. -/
noncomputable def syncedState {N r M m : ℕ} [NeZero N] (x : Fin N → Fin M)
    (φ : EuclideanSpace ℂ (QJVertex N r)) : WalkState N r m :=
  WithLp.toLp 2 fun p ↦
    if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = fun k ↦ bitEncode m (x (sortedElem p.2.2.1 k)) then
      φ.ofLp p.2.2.1
    else 0

/-- Coordinate formula for `syncedState`. -/
theorem syncedState_apply {N r M m : ℕ} [NeZero N] (x : Fin N → Fin M)
    (φ : EuclideanSpace ℂ (QJVertex N r)) (p : Fin N × BitWord m × WalkWork N r m) :
    (syncedState x φ).ofLp p =
      if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = fun k ↦ bitEncode m (x (sortedElem p.2.2.1 k)) then
        φ.ofLp p.2.2.1
      else 0 := by
  simp [syncedState]

/-- Initial state of Algorithm 1 (Step 1): uniform superposition over all vertices `(S, y)` with
zeroed query, answer, and value-slot registers. -/
noncomputable def initWalkState (N r m : ℕ) [NeZero N] : WalkState N r m :=
  WithLp.toLp 2 fun p ↦
    if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = 0 then
      ((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ)
    else 0

/-- Coordinate formula for `initWalkState`. -/
theorem initWalkState_apply (N r m : ℕ) [NeZero N] (p : Fin N × BitWord m × WalkWork N r m) :
    (initWalkState N r m).ofLp p =
      if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = 0 then
        (((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp [initWalkState]

/-- Initial state `initWalkState` has unit norm whenever `r < N`. -/
theorem norm_initWalkState {N r m : ℕ} [NeZero N] (hr : r < N) :
    ‖initWalkState N r m‖ = 1 := by
  have hpos : 0 < Fintype.card (QJVertex N r) := by
    rw [card_qjVertex]
    exact Nat.mul_pos (Nat.choose_pos hr.le) (Nat.sub_pos_of_lt hr)
  have hsq : ‖initWalkState N r m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ p : Fin N × BitWord m × WalkWork N r m, ‖(initWalkState N r m).ofLp p‖ ^ 2 =
        ∑ _v : QJVertex N r, (((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ) ^ 2) := by
      have h1 : ∀ p : Fin N × BitWord m × WalkWork N r m,
          ‖(initWalkState N r m).ofLp p‖ ^ 2 =
            if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = 0 then
              ((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ) ^ 2
            else 0 := by
        intro p
        simp only [initWalkState, WithLp.ofLp_toLp]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · simp
      simp_rw [h1, ← sum_filter]
      refine Finset.sum_bij (fun p _ ↦ p.2.2.1) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        rcases p₁ with ⟨q₁, b₁, v₁, f₁⟩
        rcases p₂ with ⟨q₂, b₂, v₂, f₂⟩
        simp only at hp₁ hp₂ h
        subst h; simp [hp₁.1, hp₁.2.1, hp₁.2.2, hp₂.1, hp₂.2.1, hp₂.2.2]
      · intro v _
        exact ⟨(0, 0, v, 0), by simp, rfl⟩
      · intro _ _; rfl
    rw [hsum, sum_const, card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Permutation decoding unitary `P_k` for Step 2: swaps query index `0 ↔ sortedElem v k` and
answer register `b ↔ f k`. Independent of `x` and involutive. -/
def decodeSwapSlotPerm {N r m : ℕ} [NeZero N] (k : Fin r) :
    Equiv.Perm (Fin N × BitWord m × WalkWork N r m) where
  toFun p :=
    (Equiv.swap 0 (sortedElem p.2.2.1 k) p.1, p.2.2.2 k,
      (p.2.2.1, Function.update p.2.2.2 k p.2.1))
  invFun p :=
    (Equiv.swap 0 (sortedElem p.2.2.1 k) p.1, p.2.2.2 k,
      (p.2.2.1, Function.update p.2.2.2 k p.2.1))
  left_inv p := by
    rcases p with ⟨q, b, v, f⟩
    refine Prod.ext (Equiv.swap_apply_self _ _ _) (Prod.ext (by simp) (Prod.ext rfl ?_))
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    rcases p with ⟨q, b, v, f⟩
    refine Prod.ext (Equiv.swap_apply_self _ _ _) (Prod.ext (by simp) (Prod.ext rfl ?_))
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]

/-- Linear isometry equivalence realizing `decodeSwapSlotPerm`. -/
noncomputable def decodeSwapSlot {N r m : ℕ} [NeZero N] (k : Fin r) :
    WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (decodeSwapSlotPerm k)

/-- Coordinate formula for `decodeSwapSlot`. -/
theorem decodeSwapSlot_apply {N r m : ℕ} [NeZero N] (k : Fin r) (ψ : WalkState N r m)
    (p : Fin N × BitWord m × WalkWork N r m) :
    (decodeSwapSlot k ψ).ofLp p =
      ψ.ofLp (Equiv.swap 0 (sortedElem p.2.2.1 k) p.1, p.2.2.2 k,
        (p.2.2.1, Function.update p.2.2.2 k p.2.1)) := by
  simp [decodeSwapSlot, decodeSwapSlotPerm]

/-- Permutation decoding unitary `P_y` for Steps 3(b)(ii) and (iv): swaps query index `0 ↔ v.elem`.
Independent of `x` and involutive. -/
def decodeSwapElemPerm (N r m : ℕ) [NeZero N] :
    Equiv.Perm (Fin N × BitWord m × WalkWork N r m) where
  toFun p := (Equiv.swap 0 p.2.2.1.elem p.1, p.2.1, p.2.2)
  invFun p := (Equiv.swap 0 p.2.2.1.elem p.1, p.2.1, p.2.2)
  left_inv p := by
    rcases p with ⟨q, b, v, f⟩
    exact Prod.ext (Equiv.swap_apply_self _ _ _) rfl
  right_inv p := by
    rcases p with ⟨q, b, v, f⟩
    exact Prod.ext (Equiv.swap_apply_self _ _ _) rfl

/-- Linear isometry equivalence realizing `decodeSwapElemPerm`. -/
noncomputable def decodeSwapElem (N r m : ℕ) [NeZero N] :
    WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (decodeSwapElemPerm N r m)

/-- Coordinate formula for `decodeSwapElem`. -/
theorem decodeSwapElem_apply (N r m : ℕ) [NeZero N] (ψ : WalkState N r m)
    (p : Fin N × BitWord m × WalkWork N r m) :
    (decodeSwapElem N r m ψ).ofLp p =
      ψ.ofLp (Equiv.swap 0 p.2.2.1.elem p.1, p.2.1, p.2.2) := by
  simp [decodeSwapElem, decodeSwapElemPerm]

/-- Unitary `U_A(θ₁)` lifted to act on the vertex register of `WalkState N r m` (Step 3(b)(i)). -/
noncomputable def liftUA {N r m : ℕ} (hr : r < N) (θ₁ : ℝ) :
    WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m :=
  let e : (Fin N × BitWord m × WalkWork N r m) ≃
      ((Fin N × BitWord m × (Fin r → BitWord m)) × QJVertex N r) :=
    { toFun := fun ⟨q, b, v, f⟩ ↦ ((q, b, f), v)
      invFun := fun ⟨⟨q, b, f⟩, v⟩ ↦ (q, b, v, f)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd _ _).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ ↦ fun _ ↦ ℂ)).trans
      ((LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ walkUA hr θ₁).trans
        (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd _ _).symm).trans
          (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ ↦ fun _ ↦ ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm)))

/-- Coordinate formula for `liftUA`. -/
theorem liftUA_apply {N r m : ℕ} (hr : r < N) (θ₁ : ℝ) (ψ : WalkState N r m)
    (q : Fin N) (b : BitWord m) (v : QJVertex N r) (f : Fin r → BitWord m) :
    (liftUA hr θ₁ ψ).ofLp (q, b, v, f) =
      (walkUA hr θ₁ (WithLp.toLp 2 fun w ↦ ψ.ofLp (q, b, w, f))).ofLp v := by
  unfold liftUA; rfl

/-- Value map `Fin N → BitWord m` reconstructed from a basis state `((S, y), f, b)` on the
`(r + 1)`-element support `S ∪ {y}` (zero outside `S ∪ {y}`). Used to define the clique
equivalence classes of `U_B^{EXT}(θ₂)` (Eqs. (3)–(4)). -/
@[expose] def slotValueMap {N r m : ℕ} (v : QJVertex N r) (f : Fin r → BitWord m) (b : BitWord m) :
    Fin N → BitWord m :=
  fun i ↦
    if i = v.elem then b
    else if hi : i ∈ v.subset then
      f ((v.subset.orderIsoOfFin v.card_subset).symm ⟨i, hi⟩)
    else 0

/-- Evaluation of `slotValueMap` at the distinguished element `v.elem`. -/
theorem slotValueMap_self {N r m : ℕ} (v : QJVertex N r) (f : Fin r → BitWord m) (b : BitWord m) :
    slotValueMap v f b v.elem = b := by
  simp [slotValueMap]

/-- Evaluation of `slotValueMap` at the `k`-th sorted element of `v.subset`. -/
theorem slotValueMap_sortedElem {N r m : ℕ} (v : QJVertex N r) (f : Fin r → BitWord m)
    (b : BitWord m) (k : Fin r) :
    slotValueMap v f b (sortedElem v k) = f k := by
  have hmem : sortedElem v k ∈ v.subset := Finset.orderEmbOfFin_mem v.subset v.card_subset k
  have hne : sortedElem v k ≠ v.elem := fun h ↦ v.elem_notMem (h ▸ hmem)
  simp only [slotValueMap, hne, ↓reduceIte, hmem, ↓reduceDIte]
  have hidx : (v.subset.orderIsoOfFin v.card_subset).symm ⟨sortedElem v k, hmem⟩ = k :=
    (v.subset.orderIsoOfFin v.card_subset).symm_apply_apply k
  rw [hidx]

/-- Reconstructed value map for a synchronized basis state on input `x`. -/
theorem slotValueMap_synced {N r M m : ℕ} (x : Fin N → Fin M) (v : QJVertex N r) :
    slotValueMap v (fun k ↦ bitEncode m (x (sortedElem v k))) (bitEncode m (x v.elem)) =
      fun i ↦ if i ∈ insert v.elem v.subset then bitEncode m (x i) else 0 := by
  ext i
  simp only [slotValueMap, mem_insert]
  by_cases hie : i = v.elem
  · subst hie; simp
  · by_cases his : i ∈ v.subset
    · simp only [hie, ↓reduceIte, his, ↓reduceDIte, false_or]
      have hval : sortedElem v ((v.subset.orderIsoOfFin v.card_subset).symm ⟨i, his⟩) = i :=
        congrArg Subtype.val ((v.subset.orderIsoOfFin v.card_subset).apply_symm_apply ⟨i, his⟩)
      rw [hval]
    · simp [hie, his]

/-- Two-register clique equivalence relation for `U_B^{EXT}(θ₂)` (Eqs. (3)–(4)): same query index
`q`, same `(r + 1)`-element subset `S ∪ {y}`, and same reconstructed value map on `S ∪ {y}`. -/
@[expose] def extBRel {N r m : ℕ} (p₁ p₂ : Fin N × BitWord m × WalkWork N r m) : Prop :=
  p₁.1 = p₂.1 ∧
    insert p₁.2.2.1.elem p₁.2.2.1.subset = insert p₂.2.2.1.elem p₂.2.2.1.subset ∧
    slotValueMap p₁.2.2.1 p₁.2.2.2 p₁.2.1 = slotValueMap p₂.2.2.1 p₂.2.2.2 p₂.2.1

instance instDecidableExtBRel {N r m : ℕ} :
    DecidableRel (extBRel (N := N) (r := r) (m := m)) := by
  intro p₁ p₂; unfold extBRel; infer_instance

/-- Every `extBRel` equivalence class has cardinality `r + 1`. -/
theorem card_extBRel {N r m : ℕ} (p : Fin N × BitWord m × WalkWork N r m) :
    (univ.filter fun q ↦ extBRel p q).card = r + 1 := by
  rcases p with ⟨q₀, b₀, v₀, f₀⟩
  let T : Finset (Fin N) := insert v₀.elem v₀.subset
  have hTcard : T.card = r + 1 := by
    rw [card_insert_of_notMem v₀.elem_notMem, v₀.card_subset]
  let g : Fin N → BitWord m := slotValueMap v₀ f₀ b₀
  have hbij : (univ.filter fun q : Fin N × BitWord m × WalkWork N r m ↦
      extBRel (q₀, b₀, v₀, f₀) q).card = (univ : Finset { y : Fin N // y ∈ T }).card := by
    refine Finset.card_bij (fun q hq ↦ ⟨q.2.2.1.elem, ?_⟩) ?_ ?_ ?_
    · have hq' : extBRel (q₀, b₀, v₀, f₀) q := (Finset.mem_filter.mp hq).2
      dsimp only [T]; rw [hq'.2.1]; exact mem_insert_self _ _
    · intro _ _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hy
      have hp₁' : extBRel (q₀, b₀, v₀, f₀) p₁ := (Finset.mem_filter.mp hp₁).2
      have hp₂' : extBRel (q₀, b₀, v₀, f₀) p₂ := (Finset.mem_filter.mp hp₂).2
      rcases p₁ with ⟨q₁, b₁, v₁, f₁⟩
      rcases p₂ with ⟨q₂, b₂, v₂, f₂⟩
      have helem : v₁.elem = v₂.elem := congrArg Subtype.val hy
      have hsub : v₁.subset = v₂.subset := by
        have h1 : v₁.subset = (insert v₁.elem v₁.subset).erase v₁.elem :=
          (erase_insert v₁.elem_notMem).symm
        have h2 : v₂.subset = (insert v₂.elem v₂.subset).erase v₂.elem :=
          (erase_insert v₂.elem_notMem).symm
        rw [h1, h2, ← hp₁'.2.1, ← hp₂'.2.1, helem]
      have hv : v₁ = v₂ := QJVertex.ext hsub helem
      subst hv
      have hmap : slotValueMap v₁ f₁ b₁ = slotValueMap v₁ f₂ b₂ := hp₁'.2.2.symm.trans hp₂'.2.2
      have hb : b₁ = b₂ := by
        have h := congrFun hmap v₁.elem
        simp only [slotValueMap, ↓reduceIte] at h
        exact h
      have hf : f₁ = f₂ := by
        ext k j
        have hmem : sortedElem v₁ k ∈ v₁.subset :=
          Finset.orderEmbOfFin_mem v₁.subset v₁.card_subset k
        have hk : sortedElem v₁ k ≠ v₁.elem := fun heq ↦ v₁.elem_notMem (heq ▸ hmem)
        have h := congrFun hmap (sortedElem v₁ k)
        simp only [slotValueMap, hk, ↓reduceIte, hmem, ↓reduceDIte] at h
        have hidx : (v₁.subset.orderIsoOfFin v₁.card_subset).symm ⟨sortedElem v₁ k, hmem⟩ = k :=
          (v₁.subset.orderIsoOfFin v₁.card_subset).symm_apply_apply k
        rw [hidx] at h
        exact congrFun h j
      have hq12 : q₁ = q₂ := hp₁'.1.symm.trans hp₂'.1
      rw [hq12, hb, hf]
    · intro ⟨y, hy⟩ _
      have hcard : (T.erase y).card = r := by rw [card_erase_of_mem hy, hTcard]; omega
      let v : QJVertex N r := ⟨T.erase y, hcard, y, notMem_erase y T⟩
      let f : Fin r → BitWord m := fun k ↦ g (sortedElem v k)
      refine ⟨(q₀, g y, v, f), Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      refine ⟨rfl, (insert_erase hy).symm, ?_⟩
      ext i
      dsimp only [g, slotValueMap]
      by_cases hiy : i = y
      · subst hiy; simp [v]
      · by_cases hiT : i ∈ T
        · have hi_v : i ∈ v.subset := mem_erase.mpr ⟨hiy, hiT⟩
          simp only [v, hiy, ↓reduceIte, hi_v, ↓reduceDIte]
          dsimp only [f, sortedElem, g, slotValueMap]
          have hval : (v.subset.orderEmbOfFin v.card_subset
              ((v.subset.orderIsoOfFin v.card_subset).symm ⟨i, hi_v⟩) : Fin N) = i :=
            congrArg Subtype.val ((v.subset.orderIsoOfFin v.card_subset).apply_symm_apply ⟨i, hi_v⟩)
          rw [hval]
        · have hi_nv : i ∉ v.subset := fun h ↦ hiT (mem_of_mem_erase h)
          have hi_ne0 : i ≠ v₀.elem := fun h ↦ hiT (h ▸ mem_insert_self _ _)
          have hi_ns0 : i ∉ v₀.subset := fun h ↦ hiT (mem_insert_of_mem h)
          simp [v, hiy, hi_nv, hi_ne0, hi_ns0]
  rw [hbij, card_univ, Fintype.card_coe, hTcard]

/-- Extended diffusion operator `U_B^{EXT}(θ₂)` acting on the two working registers of Algorithm 1
(Step 3(b)(iii), Eqs. (3)–(4)). Independent of `x`. -/
noncomputable def extUB (N r m : ℕ) (θ₂ : ℝ) :
    WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m where
  toFun ψ := WithLp.toLp 2 fun p ↦
    ψ.ofLp p - (1 - Complex.exp (Complex.I * θ₂)) *
      (((r + 1 : ℝ)⁻¹ : ℂ) * ∑ q with extBRel p q, ψ.ofLp q)
  invFun ψ := WithLp.toLp 2 fun p ↦
    ψ.ofLp p - (1 - Complex.exp (Complex.I * (-θ₂))) *
      (((r + 1 : ℝ)⁻¹ : ℂ) * ∑ q with extBRel p q, ψ.ofLp q)
  map_add' ψ₁ ψ₂ := by
    ext p; simp only [WithLp.ofLp_add, Pi.add_apply, sum_add_distrib]; ring
  map_smul' c ψ := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]; ring
  left_inv ψ := by
    have h := proj_phase_comp (extBRel (N := N) (r := r) (m := m))
      (fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩)
      (r + 1) (Nat.succ_pos r) card_extBRel (-θ₂) θ₂ ψ
    simpa [Nat.cast_add, Nat.cast_one, neg_add_cancel] using h
  right_inv ψ := by
    have h := proj_phase_comp (extBRel (N := N) (r := r) (m := m))
      (fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩)
      (r + 1) (Nat.succ_pos r) card_extBRel θ₂ (-θ₂) ψ
    simpa [Nat.cast_add, Nat.cast_one, add_neg_cancel] using h
  norm_map' ψ := by
    have hsq := proj_phase_norm_sq (extBRel (N := N) (r := r) (m := m))
      (fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩)
      (r + 1) (Nat.succ_pos r) card_extBRel θ₂ ψ
    simpa [Nat.cast_add, Nat.cast_one] using
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `extUB`. -/
theorem extUB_apply (N r m : ℕ) (θ₂ : ℝ) (ψ : WalkState N r m)
    (p : Fin N × BitWord m × WalkWork N r m) :
    (extUB N r m θ₂ ψ).ofLp p =
      ψ.ofLp p - (1 - Complex.exp (Complex.I * θ₂)) *
        (((r + 1 : ℝ)⁻¹ : ℂ) * ∑ q with extBRel p q, ψ.ofLp q) := by
  simp [extUB]

/-- Two-register marking operator `R_T(α)` (Steps 3(a) and 3(c)): multiplies `|0⟩|0⟩|S, y⟩|f⟩` by
`e^{i α}` if the stored `r` values `f` contain a colliding pair. Independent of `x`. -/
noncomputable def extMarkOp (N r m : ℕ) [NeZero N] (α : ℝ) :
    WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
      Complex.exp (Complex.I * α) else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p ↦
    (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
      Complex.exp (Complex.I * (-α)) else 1) * ψ.ofLp p
  map_add' ψ₁ ψ₂ := by ext p; simp [mul_add]
  map_smul' c ψ := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext p
    change (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
        Complex.exp (Complex.I * (-α)) else 1) *
      ((if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
        Complex.exp (Complex.I * α) else 1) * ψ.ofLp p) = ψ.ofLp p
    split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]; simp
    · simp
  right_inv ψ := by
    ext p
    change (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
        Complex.exp (Complex.I * α) else 1) *
      ((if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
        Complex.exp (Complex.I * (-α)) else 1) * ψ.ofLp p) = ψ.ofLp p
    split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]; simp
    · simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p ↦
        (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
          Complex.exp (Complex.I * α) else 1) * ψ.ofLp p : WalkState N r m)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ ↦ ?_
      change ‖(if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
          Complex.exp (Complex.I * α) else 1) * ψ.ofLp p‖ ^ 2 = ‖ψ.ofLp p‖ ^ 2
      split_ifs
      · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      · rw [one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `extMarkOp`. -/
theorem extMarkOp_apply (N r m : ℕ) [NeZero N] (α : ℝ) (ψ : WalkState N r m)
    (p : Fin N × BitWord m × WalkWork N r m) :
    (extMarkOp N r m α ψ).ofLp p =
      (if p.1 = 0 ∧ p.2.1 = 0 ∧ ¬ Function.Injective p.2.2.2 then
        Complex.exp (Complex.I * α) else 1) * ψ.ofLp p := by
  simp [extMarkOp]

/-- Measurement readout for Step 4 of Algorithm 1: inspects the stored `r` values `f` of `(S, y)`;
if two slots `a < b` carry the same value, outputs `some ⟨(S_a, S_b), _⟩`, else `none`. -/
noncomputable def walkReadout (N r m : ℕ) (p : Fin N × BitWord m × WalkWork N r m) :
    PromisedEDOutput N := by
  classical
  exact if h : ∃ a b : Fin r, a < b ∧ p.2.2.2 a = p.2.2.2 b then
    let a := Classical.choose h
    let hb := Classical.choose_spec h
    let b := Classical.choose hb
    let hab := Classical.choose_spec hb
    some ⟨(sortedElem p.2.2.1 a, sortedElem p.2.2.1 b),
      (p.2.2.1.subset.orderEmbOfFin p.2.2.1.card_subset).strictMono hab.1⟩
  else none

/-- When the stored `r` values are injective, `walkReadout` returns `none`. -/
theorem walkReadout_eq_none_of_injective {N r m : ℕ}
    {p : Fin N × BitWord m × WalkWork N r m} (hinj : Function.Injective p.2.2.2) :
    walkReadout N r m p = none := by
  classical
  have hneg : ¬ ∃ a b : Fin r, a < b ∧ p.2.2.2 a = p.2.2.2 b := by
    rintro ⟨a, b, hab, heq⟩
    exact hab.ne (hinj heq)
  simp [walkReadout, hneg]

/-- When the stored `r` values encode `x` injectively and `x` has unique colliding pair `(i₁, i₂)`
inside `v.subset`, `walkReadout` returns `some ⟨(i₁, i₂), hi⟩`. -/
theorem walkReadout_eq_some_of_unique {N r M m : ℕ} {x : Fin N → Fin M} {i₁ i₂ : Fin N}
    (hM : M ≤ 2 ^ m) (huniq : IsUniqueCollidingPair x i₁ i₂)
    {p : Fin N × BitWord m × WalkWork N r m}
    (hf : p.2.2.2 = fun k ↦ bitEncode m (x (sortedElem p.2.2.1 k)))
    (hi₁ : i₁ ∈ p.2.2.1.subset) (hi₂ : i₂ ∈ p.2.2.1.subset) :
    walkReadout N r m p = some ⟨(i₁, i₂), huniq.1⟩ := by
  classical
  have hex : ∃ a b : Fin r, a < b ∧ p.2.2.2 a = p.2.2.2 b := by
    let iso := p.2.2.1.subset.orderIsoOfFin p.2.2.1.card_subset
    refine ⟨iso.symm ⟨i₁, hi₁⟩, iso.symm ⟨i₂, hi₂⟩, ?_, ?_⟩
    · exact iso.symm.strictMono (by exact huniq.1)
    · rw [hf]
      dsimp only
      have h1 : sortedElem p.2.2.1 (iso.symm ⟨i₁, hi₁⟩) = i₁ :=
        congrArg Subtype.val (iso.apply_symm_apply ⟨i₁, hi₁⟩)
      have h2 : sortedElem p.2.2.1 (iso.symm ⟨i₂, hi₂⟩) = i₂ :=
        congrArg Subtype.val (iso.apply_symm_apply ⟨i₂, hi₂⟩)
      rw [h1, h2, huniq.2.1]
  simp only [walkReadout, hex, ↓reduceDIte]
  congr 1
  set a := Classical.choose hex
  set b := Classical.choose (Classical.choose_spec hex)
  have hab : a < b ∧ p.2.2.2 a = p.2.2.2 b := Classical.choose_spec (Classical.choose_spec hex)
  have hlt : sortedElem p.2.2.1 a < sortedElem p.2.2.1 b :=
    (p.2.2.1.subset.orderEmbOfFin p.2.2.1.card_subset).strictMono hab.1
  have hval : x (sortedElem p.2.2.1 a) = x (sortedElem p.2.2.1 b) :=
    bitEncode_injective hM ((congrFun hf a).symm.trans (hab.2.trans (congrFun hf b)))
  exact Subtype.ext (Prod.ext (huniq.2.2 _ _ hlt hval).1 (huniq.2.2 _ _ hlt hval).2)

/-- Unitary sequence for a single query wrapped by pre- and post-unitaries: given a list of
`T` pairs `(pre_t, post_t)` (`t = 0, ..., T - 1`), produces the `(T + 1)`-element schedule
`U : ℕ → H →ₗᵢ[ℂ] H` for `Cslib.Quantum.runValue` such that `runValue step U ψ₀ x T` applies
`post_{T-1} ∘ O_x ∘ pre_{T-1} ∘ ⋯ ∘ post_0 ∘ O_x ∘ pre_0` to `ψ₀`. -/
noncomputable def scheduleOfPairs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (pairs : List ((H ≃ₗᵢ[ℂ] H) × (H ≃ₗᵢ[ℂ] H))) : ℕ → H →ₗᵢ[ℂ] H :=
  fun t ↦
    if t = 0 then
      match pairs[0]? with
      | some (pre, _) => pre.toLinearIsometry
      | none => LinearIsometry.id
    else
      match pairs[t - 1]?, pairs[t]? with
      | some (_, post), some (pre, _) => (post.trans pre).toLinearIsometry
      | some (_, post), none => post.toLinearIsometry
      | none, _ => LinearIsometry.id

/-- Composition law for `scheduleOfPairs`: `runValue` over `pairs` applies each `(pre, O_x, post)`
block sequentially. -/
theorem runValue_scheduleOfPairs {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x : ι → α) (ψ₀ : ValueState ι V W)
    (pairs : List ((ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) ×
      (ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W))) :
    runValue step (scheduleOfPairs pairs) ψ₀ x pairs.length =
      pairs.foldl (fun ψ pr ↦ pr.2 (valueOracle step x (pr.1 ψ))) ψ₀ := by
  -- Prove a stronger statement for prefix k ≤ pairs.length!
  have hprefix : ∀ k, (hk : k ≤ pairs.length) →
      runValue step (scheduleOfPairs pairs) ψ₀ x k =
        match pairs[k]? with
        | some (pre, _) =>
            pre ((pairs.take k).foldl (fun ψ pr ↦ pr.2 (valueOracle step x (pr.1 ψ))) ψ₀)
        | none =>
            (pairs.take k).foldl (fun ψ pr ↦ pr.2 (valueOracle step x (pr.1 ψ))) ψ₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [runValue, scheduleOfPairs, ↓reduceIte, List.take_zero, List.foldl_nil]
      cases pairs[0]? <;> rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < pairs.length := Nat.lt_of_succ_le hk
      have hprev := ih hk_lt.le
      have hk_some : pairs[k]? = some (pairs[k]'hk_lt) := List.getElem?_eq_getElem hk_lt
      rw [hk_some] at hprev
      rw [runValue, hprev]
      have htake : pairs.take (k + 1) = pairs.take k ++ [pairs[k]'hk_lt] :=
        List.take_succ_eq_append_getElem hk_lt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [scheduleOfPairs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hk_some]
      cases hnext : pairs[k + 1]? with
      | none => rfl
      | some pr => rfl
  have hlen := hprefix pairs.length le_rfl
  rw [List.getElem?_eq_none le_rfl, List.take_length] at hlen
  exact hlen

/-- Prepends a unitary `U` before the `pre` component of the head pair in a schedule list. -/
@[expose] noncomputable def prependFirst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : List ((E ≃ₗᵢ[ℂ] E) × (E ≃ₗᵢ[ℂ] E)) → List ((E ≃ₗᵢ[ℂ] E) × (E ≃ₗᵢ[ℂ] E))
  | [] => []
  | (pre0, post0) :: rest => (U.trans pre0, post0) :: rest

/-- `prependFirst` on an empty schedule list returns `[]`. -/
theorem prependFirst_nil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : prependFirst U [] = [] := rfl

/-- `prependFirst` on a cons pair prepends `U` to the head `pre` unitary. -/
theorem prependFirst_cons {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U pre0 post0 : E ≃ₗᵢ[ℂ] E) (rest : List ((E ≃ₗᵢ[ℂ] E) × (E ≃ₗᵢ[ℂ] E))) :
    prependFirst U ((pre0, post0) :: rest) = (U.trans pre0, post0) :: rest := rfl

/-- Length invariance of `prependFirst`. -/
theorem prependFirst_length {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (l : List ((E ≃ₗᵢ[ℂ] E) × (E ≃ₗᵢ[ℂ] E))) :
    (prependFirst U l).length = l.length := by
  cases l with
  | nil => rfl
  | cons hd tl => rcases hd with ⟨pre0, post0⟩; rfl

/-- The list of `(pre, post)` unitary pairs around each oracle query in Algorithm 1
(`alg:main_block`), having exact length `r + 4 * t₁ * ct₂`. -/
@[expose] noncomputable def alg1Pairs {N r m : ℕ} [NeZero N] (hr : r < N)
    (t₁ ct₂ : ℕ) (θ₁ θ₂ α₁ α₂ : ℝ) :
    List ((WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m) × (WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m)) :=
  let step2 : List _ := (List.finRange r).map fun k ↦
    (decodeSwapSlot k, decodeSwapSlot k)
  let innerOne : List _ :=
    [((liftUA hr θ₁).trans (decodeSwapElem N r m),
      (decodeSwapElem N r m).trans (extUB N r m θ₂)),
     (decodeSwapElem N r m, decodeSwapElem N r m)]
  let innerBlock (α : ℝ) : List _ :=
    prependFirst (extMarkOp N r m α) (List.flatten (List.replicate ct₂ innerOne))
  let outerOne : List _ := innerBlock α₁ ++ innerBlock α₂
  step2 ++ List.flatten (List.replicate t₁ outerOne)

/-- Exact query count of Algorithm 1 (`alg:main_block`): `r + 4 * t₁ * ct₂` queries (when
`ct₂ ≥ 1`). -/
theorem alg1Pairs_length {N r m : ℕ} [NeZero N] (hr : r < N)
    (t₁ ct₂ : ℕ) (θ₁ θ₂ α₁ α₂ : ℝ) :
    (alg1Pairs (m := m) hr t₁ ct₂ θ₁ θ₂ α₁ α₂).length = r + 4 * t₁ * ct₂ := by
  unfold alg1Pairs
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul, prependFirst_length, List.length_cons,
    List.length_nil]
  ring

/-- The quantum value-query unitary schedule of Algorithm 1 (`alg:main_block`). -/
@[expose] noncomputable def alg1Unitaries {N r m : ℕ} [NeZero N] (hr : r < N)
    (t₁ ct₂ : ℕ) (θ₁ θ₂ α₁ α₂ : ℝ) : ℕ → WalkState N r m →ₗᵢ[ℂ] WalkState N r m :=
  scheduleOfPairs (alg1Pairs hr t₁ ct₂ θ₁ θ₂ α₁ α₂)

/-- Fold expansion of `runValue` on `alg1Unitaries` after `r + 4 * t₁ * ct₂` queries. -/
theorem runValue_alg1Unitaries_eq_foldl {N r M m : ℕ} [NeZero N] (hr : r < N)
    (t₁ ct₂ : ℕ) (θ₁ θ₂ α₁ α₂ : ℝ) (x : Fin N → Fin M) (ψ₀ : WalkState N r m) :
    let E := WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m
    let step2 : List (E × E) := (List.finRange r).map fun k ↦
      (decodeSwapSlot (m := m) k, decodeSwapSlot (m := m) k)
    let innerOne : List (E × E) :=
      [((liftUA (m := m) hr θ₁).trans (decodeSwapElem N r m),
        (decodeSwapElem N r m).trans (extUB N r m θ₂)),
       (decodeSwapElem N r m, decodeSwapElem N r m)]
    let innerBlock (α : ℝ) : List (E × E) :=
      prependFirst (extMarkOp N r m α) (List.flatten (List.replicate ct₂ innerOne))
    let outerOne : List (E × E) := innerBlock α₁ ++ innerBlock α₂
    runValue (xorStep m M) (alg1Unitaries hr t₁ ct₂ θ₁ θ₂ α₁ α₂) ψ₀ x (r + 4 * t₁ * ct₂) =
      (step2 ++ List.flatten (List.replicate t₁ outerOne)).foldl
        (fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ))) ψ₀ := by
  have hlen := alg1Pairs_length (m := m) hr t₁ ct₂ θ₁ θ₂ α₁ α₂
  rw [← hlen, alg1Unitaries, runValue_scheduleOfPairs]
  simp only [alg1Pairs]

end Papers.arxiv_2211_05443
