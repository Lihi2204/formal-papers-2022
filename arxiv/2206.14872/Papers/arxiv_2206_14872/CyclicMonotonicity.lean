module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "On Carlier's inequality", arXiv:2206.14872 (v1), https://arxiv.org/abs/2206.14872.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2206_14872.CarlierDuality

import PaperLib.Analysis.Variational.MoreauDecomposition

/-!
# Cyclic Monotonicity and Higher-Order Fitzpatrick Functions

Formalization under standard Lean axioms of the first half of Section 7 (*Cyclic monotonicity*,
, lines 1556–1608) of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*On Carlier's inequality* (`arXiv:2206.14872v1`). On a real Hilbert space $X$, we formalize
$n$-cyclic monotonicity, the Fitzpatrick function of order $n$, $F_{A, n}$, and
$\infty$, $F_{A, \infty} = \sup_{n \ge 2} F_{A, n}$, prove convexity and lower semicontinuity of
$F_{A, n}$, the graph characterization for maximally $n$-cyclically monotone operators (Fact 7.1),
monotonicity in the order $n$, and the subdifferential identity
$F_{\partial f, \infty}(x, x^*) = f(x) + f^*(x^*)$. The cyclic telescoping
identity and higher-order series lower bounds (Lemma 7.2–Example 7.7) appear in
`Papers.arxiv_2206_14872.HigherOrderCarlier`.

## Main declarations

- **Order-$n$ and order-$\infty$ Fitzpatrick functions**: `isKCyclicallyMonotone_iff_paper`,
  `fitzpatrickOrder`, `fitzpatrickOrder_def`, `fitzpatrickOrder_of_two_le`, `le_fitzpatrickOrder`,
  `fitzpatrickOrder_le_iff`, `fitzpatrickOrder_two_eq_fitzpatrick`,
  `convex_epigraph_fitzpatrickOrder`, `lowerSemicontinuous_fitzpatrickOrder`,
  `fitzpatrickOrderInf`, `fitzpatrickOrderInf_def`, `fitzpatrickOrder_le_fitzpatrickOrderInf`,
  `fitzpatrickOrderInf_le_iff`.
- **Fact 7.1, ordering, and subdifferential identity**:
  `IsMaximalKCyclicallyMonotone`, `isMaximalKCyclicallyMonotone_def`,
  `IsMaximalKCyclicallyMonotone.isKCyclicallyMonotone`, `fitzpatrickOrder_eq_inner_of_mem`,
  `inner_lt_fitzpatrickOrder_of_notMem`, `fitzpatrickOrder_eq_inner_iff`,
  `fitzpatrickOrder_mono`, `inner_le_fitzpatrickOrder`, `tendsto_fitzpatrickOrder_atTop`,
  `fitzpatrickOrderInf_subdifferential_le_add_fenchelConjugate`,
  `fitzpatrickOrderInf_subdifferential_eq_add_fenchelConjugate`.

## Source correspondence

- `main.tex`, Section 7:
  - $n$-cyclic monotonicity & order-$n$ Fitzpatrick function:
    `isKCyclicallyMonotone_iff_paper`, `fitzpatrickOrder`, `fitzpatrickOrder_two_eq_fitzpatrick`,
    `convex_epigraph_fitzpatrickOrder`, `lowerSemicontinuous_fitzpatrickOrder`,
    `fitzpatrickOrderInf`.
  - Fact 7.1 (lines 1590–1593): `IsMaximalKCyclicallyMonotone`,
    `fitzpatrickOrder_eq_inner_of_mem`, `inner_lt_fitzpatrickOrder_of_notMem`,
    `fitzpatrickOrder_eq_inner_iff`.
  - Ordering  & identity  (lines 1595–1605):
    `fitzpatrickOrder_mono`, `inner_le_fitzpatrickOrder`, `tendsto_fitzpatrickOrder_atTop`,
    `fitzpatrickOrderInf_subdifferential_eq_add_fenchelConjugate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_14872

/-! ### Section 7.1: $n$-Cyclic Monotonicity and the Fitzpatrick Function of Order $n$ -/

section FitzpatrickOrder

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Equivalence between `MonotoneOperator.IsKCyclicallyMonotone n A` and the paper's cycle-sum
formulation $\sum_{k=1}^n \langle a_{k+1} - a_k, a_k^* \rangle \le 0$ for $n \ge 2$. -/
theorem isKCyclicallyMonotone_iff_paper {n : ℕ} (hn : 2 ≤ n) (A : X → Set X) :
    MonotoneOperator.IsKCyclicallyMonotone n A ↔
      ∀ (a aStar : Fin n → X), (∀ k, aStar k ∈ A (a k)) →
        ∑ k : Fin n,
          ⟪a ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - a k, aStar k⟫_ℝ ≤ 0 := by
  have heq : ∀ (a aStar : Fin n → X),
      ∑ k : Fin n, ⟪a ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - a k, aStar k⟫_ℝ =
        -(∑ k : Fin n, ⟪a k - a (MonotoneOperator.cyclicNext k), aStar k⟫_ℝ) := by
    intro a aStar
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        MonotoneOperator.cyclicNext k := Fin.ext rfl
    rw [hidx, show a (MonotoneOperator.cyclicNext k) - a k =
      -(a k - a (MonotoneOperator.cyclicNext k)) by abel, inner_neg_left]
  simp_rw [MonotoneOperator.isKCyclicallyMonotone_iff, heq, neg_nonpos]

private noncomputable def fitzpatrickOrderTerm (n : ℕ) (x xStar : X)
    (a aStar : Fin (n - 1) → X) : ℝ :=
  if hn : 2 ≤ n then
    ⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
      ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
      ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ
  else 0

private lemma fitzpatrickOrderTerm_of_two_le {n : ℕ} (hn : 2 ≤ n) (x xStar : X)
    (a aStar : Fin (n - 1) → X) :
    fitzpatrickOrderTerm n x xStar a aStar =
      ⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ :=
  dite_eq_left hn

/-- The Fitzpatrick function of order $n$ ($n \ge 2$), $F_{A, n}(x, x^*)$, defined as the supremum
over $(n - 1)$-tuples $(a_1, a_1^*), \dots, (a_{n-1}, a_{n-1}^*) \in \mathrm{gra}\, A$ of
$\langle x, x^* \rangle + \langle x - a_{n-1}, a_{n-1}^* \rangle + \langle a_1 - x, x^* \rangle
+ \sum_{k=1}^{n-2} \langle a_{k+1} - a_k, a_k^* \rangle$ (and $\bot$ when $n < 2$). -/
noncomputable def fitzpatrickOrder (n : ℕ) (A : X → Set X) (x xStar : X) : EReal :=
  if hn : 2 ≤ n then
    ⨆ (a : Fin (n - 1) → X) (aStar : Fin (n - 1) → X) (_ : ∀ k, aStar k ∈ A (a k)),
      ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal)
  else ⊥

/-- Definitional unfolding of `fitzpatrickOrder`. -/
theorem fitzpatrickOrder_def (n : ℕ) (A : X → Set X) (x xStar : X) :
    fitzpatrickOrder n A x xStar =
      if hn : 2 ≤ n then
        ⨆ (a : Fin (n - 1) → X) (aStar : Fin (n - 1) → X) (_ : ∀ k, aStar k ∈ A (a k)),
          ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
            ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
            ∑ k : Fin (n - 2),
              ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
                aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal)
      else ⊥ :=
  rfl

/-- Evaluation of `fitzpatrickOrder n A x xStar` when `2 ≤ n`. -/
theorem fitzpatrickOrder_of_two_le {n : ℕ} (hn : 2 ≤ n) (A : X → Set X) (x xStar : X) :
    fitzpatrickOrder n A x xStar =
      ⨆ (a : Fin (n - 1) → X) (aStar : Fin (n - 1) → X) (_ : ∀ k, aStar k ∈ A (a k)),
        ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
          ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
          ∑ k : Fin (n - 2),
            ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
              aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) :=
  dite_eq_left hn

/-- Every $(n - 1)$-tuple in $\mathrm{gra}\, A$ gives a lower bound on
`fitzpatrickOrder n A x xStar` when $n \ge 2$. -/
theorem le_fitzpatrickOrder {n : ℕ} (hn : 2 ≤ n) {A : X → Set X} (x xStar : X)
    {a aStar : Fin (n - 1) → X} (ha : ∀ k, aStar k ∈ A (a k)) :
    ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
      ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
      ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) ≤
      fitzpatrickOrder n A x xStar := by
  rw [fitzpatrickOrder_of_two_le hn]
  exact le_iSup₂_of_le a aStar (le_iSup (fun _ : ∀ k, aStar k ∈ A (a k) ↦ _) ha)

/-- Upper-bound characterization of `fitzpatrickOrder n A x xStar` when $n \ge 2$. -/
theorem fitzpatrickOrder_le_iff {n : ℕ} (hn : 2 ≤ n) {A : X → Set X} {x xStar : X} {c : EReal} :
    fitzpatrickOrder n A x xStar ≤ c ↔
      ∀ (a aStar : Fin (n - 1) → X), (∀ k, aStar k ∈ A (a k)) →
        ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
          ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
          ∑ k : Fin (n - 2),
            ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
              aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) ≤ c := by
  rw [fitzpatrickOrder_of_two_le hn]
  simp only [iSup_le_iff]

/-- Order-$2$ Fitzpatrick function coincides with the standard Fitzpatrick function:
$F_{A, 2}(x, x^*) = F_A(x, x^*)$. -/
theorem fitzpatrickOrder_two_eq_fitzpatrick (A : X → Set X) (x xStar : X) :
    fitzpatrickOrder 2 A x xStar = MonotoneOperator.fitzpatrick A x xStar := by
  refine le_antisymm ?_ ?_
  · rw [fitzpatrickOrder_le_iff le_rfl]
    intro a aStar ha
    have hid : ⟪x, xStar⟫_ℝ + ⟪x - a ⟨0, by omega⟩, aStar ⟨0, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (2 - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ⟪x, aStar 0⟫_ℝ + ⟪a 0, xStar⟫_ℝ - ⟪a 0, aStar 0⟫_ℝ := by
      have hemp : ∑ k : Fin (2 - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
      have hz : (⟨0, by omega⟩ : Fin (2 - 1)) = 0 := Fin.ext rfl
      rw [hemp, add_zero, hz, inner_sub_left, inner_sub_left]; ring
    rw [hid]
    exact MonotoneOperator.le_fitzpatrick (x := x) (u := xStar) (ha 0)
  · rw [MonotoneOperator.fitzpatrick_le_iff]
    intro y v hv
    have hid : ((⟪x, v⟫_ℝ + ⟪y, xStar⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) =
        ((⟪x, xStar⟫_ℝ +
          ⟪x - (fun _ : Fin (2 - 1) ↦ y) ⟨0, by omega⟩,
            (fun _ : Fin (2 - 1) ↦ v) ⟨0, by omega⟩⟫_ℝ +
          ⟪(fun _ : Fin (2 - 1) ↦ y) ⟨0, by omega⟩ - x, xStar⟫_ℝ +
          ∑ k : Fin (2 - 2),
            ⟪(fun _ : Fin (2 - 1) ↦ y) ⟨k.val + 1, by have := k.isLt; omega⟩ -
                (fun _ : Fin (2 - 1) ↦ y) ⟨k.val, by have := k.isLt; omega⟩,
              (fun _ : Fin (2 - 1) ↦ v) ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) := by
      have hemp : ∑ k : Fin (2 - 2),
          ⟪(fun _ : Fin (2 - 1) ↦ y) ⟨k.val + 1, by have := k.isLt; omega⟩ -
              (fun _ : Fin (2 - 1) ↦ y) ⟨k.val, by have := k.isLt; omega⟩,
            (fun _ : Fin (2 - 1) ↦ v) ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
      rw [hemp, add_zero, EReal.coe_eq_coe_iff, inner_sub_left, inner_sub_left]; ring
    rw [hid]
    exact le_fitzpatrickOrder le_rfl x xStar (a := fun _ ↦ y) (aStar := fun _ ↦ v) fun _ ↦ hv

private lemma fitzpatrickOrderTerm_affine (n : ℕ) (a aStar : Fin (n - 1) → X)
    (p₁ p₂ : X × X) (r t : ℝ) (hrt : r + t = 1) :
    fitzpatrickOrderTerm n (r • p₁.1 + t • p₂.1) (r • p₁.2 + t • p₂.2) a aStar =
      r * fitzpatrickOrderTerm n p₁.1 p₁.2 a aStar +
        t * fitzpatrickOrderTerm n p₂.1 p₂.2 a aStar := by
  by_cases hn : 2 ≤ n
  · simp only [fitzpatrickOrderTerm_of_two_le hn]
    have h1 : ⟪r • p₁.1 + t • p₂.1, r • p₁.2 + t • p₂.2⟫_ℝ +
        ⟪(r • p₁.1 + t • p₂.1) - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - (r • p₁.1 + t • p₂.1), r • p₁.2 + t • p₂.2⟫_ℝ =
        ⟪a ⟨0, by omega⟩, r • p₁.2 + t • p₂.2⟫_ℝ +
          ⟪r • p₁.1 + t • p₂.1, aStar ⟨n - 2, by omega⟩⟫_ℝ -
          ⟪a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    have h2 (q : X × X) : ⟪q.1, q.2⟫_ℝ + ⟪q.1 - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - q.1, q.2⟫_ℝ =
        ⟪a ⟨0, by omega⟩, q.2⟫_ℝ + ⟪q.1, aStar ⟨n - 2, by omega⟩⟫_ℝ -
          ⟪a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [h1, h2 p₁, h2 p₂, inner_add_right, inner_add_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left]
    set S := ∑ k : Fin (n - 2),
      ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
        aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ
    linear_combination (-⟪a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ + S) * hrt.symm
  · simp [fitzpatrickOrderTerm, hn]

private lemma continuous_fitzpatrickOrderTerm (n : ℕ) (a aStar : Fin (n - 1) → X) :
    Continuous (fun p : X × X ↦ fitzpatrickOrderTerm n p.1 p.2 a aStar) := by
  by_cases hn : 2 ≤ n
  · simp only [fitzpatrickOrderTerm_of_two_le hn]
    fun_prop
  · simp only [fitzpatrickOrderTerm, hn, ↓reduceDIte]
    exact continuous_const

/-- As a supremum of continuous affine functions, `fitzpatrickOrder n A` has a convex real
epigraph on $X \times X$. -/
theorem convex_epigraph_fitzpatrickOrder (n : ℕ) (A : X → Set X) :
    Convex ℝ {q : (X × X) × ℝ | fitzpatrickOrder n A q.1.1 q.1.2 ≤ (q.2 : EReal)} := by
  rintro ⟨p₁, r₁⟩ (h₁ : fitzpatrickOrder n A p₁.1 p₁.2 ≤ (r₁ : EReal))
    ⟨p₂, r₂⟩ (h₂ : fitzpatrickOrder n A p₂.1 p₂.2 ≤ (r₂ : EReal)) a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  by_cases hn : 2 ≤ n
  · rw [fitzpatrickOrder_le_iff hn] at h₁ h₂ ⊢
    intro u uStar hu
    have hu₁ := EReal.coe_le_coe_iff.mp (h₁ u uStar hu)
    have hu₂ := EReal.coe_le_coe_iff.mp (h₂ u uStar hu)
    rw [EReal.coe_le_coe_iff, ← fitzpatrickOrderTerm_of_two_le hn,
      fitzpatrickOrderTerm_affine n u uStar p₁ p₂ a b hab]
    nlinarith [fitzpatrickOrderTerm_of_two_le hn p₁.1 p₁.2 u uStar,
      fitzpatrickOrderTerm_of_two_le hn p₂.1 p₂.2 u uStar]
  · rw [fitzpatrickOrder, dite_eq_right fun h ↦ absurd h hn]
    exact bot_le

/-- As a supremum of continuous affine functions, `fitzpatrickOrder n A` is lower semicontinuous
on $X \times X$. -/
theorem lowerSemicontinuous_fitzpatrickOrder (n : ℕ) (A : X → Set X) :
    LowerSemicontinuous (fun p : X × X ↦ fitzpatrickOrder n A p.1 p.2) := by
  by_cases hn : 2 ≤ n
  · have heq : (fun p : X × X ↦ fitzpatrickOrder n A p.1 p.2) =
        fun p : X × X ↦
          ⨆ (a : Fin (n - 1) → X) (aStar : Fin (n - 1) → X) (_ : ∀ k, aStar k ∈ A (a k)),
            ((fitzpatrickOrderTerm n p.1 p.2 a aStar : ℝ) : EReal) := by
      funext p
      rw [fitzpatrickOrder_of_two_le hn]
      simp only [fitzpatrickOrderTerm_of_two_le hn]
    rw [heq]
    refine lowerSemicontinuous_iSup fun a ↦ lowerSemicontinuous_iSup fun aStar ↦
      lowerSemicontinuous_iSup fun _ ↦ ?_
    exact continuous_coe_real_ereal.lowerSemicontinuous.comp
      (continuous_fitzpatrickOrderTerm n a aStar)
  · have heq : (fun p : X × X ↦ fitzpatrickOrder n A p.1 p.2) = fun _ ↦ ⊥ := by
      funext p; rw [fitzpatrickOrder, dite_eq_right fun h ↦ absurd h hn]
    rw [heq]; exact lowerSemicontinuous_const

/-- The order-$\infty$ Fitzpatrick function
$F_{A, \infty}(x, x^*) = \sup_{n \ge 2} F_{A, n}(x, x^*)$. -/
noncomputable def fitzpatrickOrderInf (A : X → Set X) (x xStar : X) : EReal :=
  ⨆ (n : ℕ) (_ : 2 ≤ n), fitzpatrickOrder n A x xStar

/-- Definitional unfolding of `fitzpatrickOrderInf`. -/
theorem fitzpatrickOrderInf_def (A : X → Set X) (x xStar : X) :
    fitzpatrickOrderInf A x xStar = ⨆ (n : ℕ) (_ : 2 ≤ n), fitzpatrickOrder n A x xStar :=
  rfl

/-- Every order-$n$ Fitzpatrick function ($n \ge 2$) is bounded above by `fitzpatrickOrderInf`. -/
theorem fitzpatrickOrder_le_fitzpatrickOrderInf {n : ℕ} (hn : 2 ≤ n) (A : X → Set X)
    (x xStar : X) :
    fitzpatrickOrder n A x xStar ≤ fitzpatrickOrderInf A x xStar :=
  le_iSup₂ (f := fun (n : ℕ) (_ : 2 ≤ n) ↦ fitzpatrickOrder n A x xStar) n hn

/-- Upper-bound characterization of `fitzpatrickOrderInf`. -/
theorem fitzpatrickOrderInf_le_iff {A : X → Set X} {x xStar : X} {c : EReal} :
    fitzpatrickOrderInf A x xStar ≤ c ↔ ∀ n : ℕ, 2 ≤ n → fitzpatrickOrder n A x xStar ≤ c := by
  simp only [fitzpatrickOrderInf_def, iSup_le_iff]

/-- A set-valued operator $A : X \to \mathcal{P}(X)$ is **maximally $n$-cyclically monotone** if it
is $n$-cyclically monotone and admits no proper $n$-cyclically monotone graph extension. -/
def IsMaximalKCyclicallyMonotone (n : ℕ) (A : X → Set X) : Prop :=
  MonotoneOperator.IsKCyclicallyMonotone n A ∧
    ∀ B : X → Set X, (∀ y, A y ⊆ B y) → MonotoneOperator.IsKCyclicallyMonotone n B → B = A

/-- Definitional unfolding of `IsMaximalKCyclicallyMonotone`. -/
theorem isMaximalKCyclicallyMonotone_def (n : ℕ) (A : X → Set X) :
    IsMaximalKCyclicallyMonotone n A ↔
      MonotoneOperator.IsKCyclicallyMonotone n A ∧
        ∀ B : X → Set X, (∀ y, A y ⊆ B y) → MonotoneOperator.IsKCyclicallyMonotone n B → B = A :=
  Iff.rfl

/-- Underlying $n$-cyclic monotonicity from `IsMaximalKCyclicallyMonotone`. -/
theorem IsMaximalKCyclicallyMonotone.isKCyclicallyMonotone {n : ℕ} {A : X → Set X}
    (hA : IsMaximalKCyclicallyMonotone n A) : MonotoneOperator.IsKCyclicallyMonotone n A :=
  hA.1

/-- First half of Fact 7.1 ([BBBRW, Corollary 2.8]): if $A$ is $n$-cyclically monotone ($n \ge 2$)
and $x^* \in A x$, then $F_{A, n}(x, x^*) = \langle x, x^* \rangle$. -/
theorem fitzpatrickOrder_eq_inner_of_mem {n : ℕ} (hn : 2 ≤ n) {A : X → Set X}
    (hA : MonotoneOperator.IsKCyclicallyMonotone n A) {x xStar : X} (hx : xStar ∈ A x) :
    fitzpatrickOrder n A x xStar = (⟪x, xStar⟫_ℝ : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [fitzpatrickOrder_le_iff hn]
    intro a aStar ha
    rw [EReal.coe_le_coe_iff]
    let b : Fin n → X := fun k ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x
    let bStar : Fin n → X := fun k ↦ if hk : k.val < n - 1 then aStar ⟨k.val, hk⟩ else xStar
    have hb : ∀ k : Fin n, bStar k ∈ A (b k) := fun k ↦ by
      dsimp only [b, bStar]
      split_ifs with hk
      · exact ha ⟨k.val, hk⟩
      · exact hx
    have hcyc := (isKCyclicallyMonotone_iff_paper hn A).mp hA b bStar hb
    have hsplit : ∑ k : Fin n, ⟪b ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - b k, bStar k⟫_ℝ =
        ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
          ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
          ∑ k : Fin (n - 2),
            ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
              aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ := by
      have hfin : ∑ k : Fin n, ⟪b ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - b k, bStar k⟫_ℝ =
          ∑ k ∈ Finset.range n,
            if hk : k < n then
              ⟪b ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ - b ⟨k, hk⟩, bStar ⟨k, hk⟩⟫_ℝ
            else 0 := by
        symm
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hfin]
      have hn1 : n = (n - 1) + 1 := by omega
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => enter [1]; rw [hn1]
      rw [Finset.sum_range_succ]
      conv_lhs => enter [1, 1]; rw [hn2]
      rw [Finset.sum_range_succ]
      have hlast : b ⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ = a ⟨0, by omega⟩ := by
        have hmod : ((n - 1) + 1) % n = 0 := by
          rw [show (n - 1) + 1 = n by omega, Nat.mod_self]
        dsimp only [b]
        simp only [hmod]
        split_ifs <;> first | omega | rfl
      have hlast_b : b ⟨n - 1, by omega⟩ = x := by simp [b]
      have hlast_bS : bStar ⟨n - 1, by omega⟩ = xStar := by simp [bStar]
      have hpen_nxt : b ⟨((n - 2) + 1) % n, Nat.mod_lt _ (by omega)⟩ = x := by
        have hidx : (⟨((n - 2) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext ((Nat.mod_eq_of_lt (by omega : (n - 2) + 1 < n)).trans (by dsimp; omega))
        rw [hidx]; simp [b]
      have hpen_b : b ⟨n - 2, by omega⟩ = a ⟨n - 2, by omega⟩ := by
        dsimp only [b]; split_ifs <;> first | omega | rfl
      have hpen_bS : bStar ⟨n - 2, by omega⟩ = aStar ⟨n - 2, by omega⟩ := by
        dsimp only [bStar]; split_ifs <;> first | omega | rfl
      have hmid : ∑ k ∈ Finset.range (n - 2),
          (if hk : k < n then
            ⟪b ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ - b ⟨k, hk⟩, bStar ⟨k, hk⟩⟫_ℝ else 0) =
          ∑ k : Fin (n - 2),
            ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
              aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ := by
        symm
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := k.isLt
        have hk_n1 : k.val < n - 1 := by omega
        have hk1 : k.val + 1 < n - 1 := by omega
        have hk2 : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_left (by omega : k.val < n)]
        simp [b, bStar, hk_n1, hk1, hk2]
      rw [dite_eq_left (by omega : n - 1 < n), dite_eq_left (by omega : n - 2 < n),
        hlast, hlast_b, hlast_bS, hpen_nxt, hpen_b, hpen_bS, hmid]
      ring
    linarith
  · have hconst := le_fitzpatrickOrder hn x xStar (a := fun _ ↦ x) (aStar := fun _ ↦ xStar)
      fun _ ↦ hx
    simpa only [sub_self, inner_zero_left, Finset.sum_const_zero, add_zero] using hconst

private lemma exists_single_entry_cycle_aux {A : X → Set X} {x xStar : X} :
    ∀ m : ℕ, ∀ (b bStar : ℕ → X),
      1 ≤ m →
      (∀ j < m, bStar j ∈ A (b j) ∨ (b j = x ∧ bStar j = xStar)) →
      b (m - 1) = x →
      bStar (m - 1) = xStar →
      0 < ∑ j ∈ Finset.range m,
        ⟪b (if j + 1 < m then j + 1 else 0) - b j, bStar j⟫_ℝ →
      ∃ (r : ℕ) (d dStar : ℕ → X), 2 ≤ r ∧ r ≤ m ∧
        (∀ k < r - 1, dStar k ∈ A (d k)) ∧
        0 < ⟪x - d (r - 2), dStar (r - 2)⟫_ℝ +
          ⟪d 0 - x, xStar⟫_ℝ +
          ∑ k ∈ Finset.range (r - 2), ⟪d (k + 1) - d k, dStar k⟫_ℝ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b bStar hm1 hb_case hbm hbSm hsum_m
    let fTerm : ℕ → ℝ := fun j ↦
      ⟪b (if j + 1 < m then j + 1 else 0) - b j, bStar j⟫_ℝ
    by_cases hother : ∃ j : ℕ, j < m - 1 ∧ ¬ (bStar j ∈ A (b j))
    · classical
      let S := (Finset.range (m - 1)).filter fun j ↦ ¬ (bStar j ∈ A (b j))
      obtain ⟨j₀, hj₀_lt, hj₀_notA⟩ := hother
      have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀_lt, hj₀_notA⟩⟩
      let j₁ := S.min' hSne
      have hj₁_mem : j₁ ∈ S := Finset.min'_mem S hSne
      have hj₁_lt : j₁ < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem).1
      have hj₁_notA : ¬ (bStar j₁ ∈ A (b j₁)) := (Finset.mem_filter.mp hj₁_mem).2
      have hj₁_x : b j₁ = x ∧ bStar j₁ = xStar :=
        (hb_case j₁ (by omega)).resolve_left hj₁_notA
      have hbefore : ∀ j < j₁, bStar j ∈ A (b j) := fun j hj ↦ by_contra fun hnotA ↦
        not_le_of_gt hj (Finset.min'_le S j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnotA⟩))
      let cyc1 : ℝ := ∑ j ∈ Finset.range (j₁ + 1),
        ⟪b (if j + 1 < j₁ + 1 then j + 1 else 0) - b j, bStar j⟫_ℝ
      let cyc2 : ℝ := ∑ t ∈ Finset.range (m - (j₁ + 1)),
        ⟪b ((j₁ + 1) + (if t + 1 < m - (j₁ + 1) then t + 1 else 0)) -
            b ((j₁ + 1) + t),
          bStar ((j₁ + 1) + t)⟫_ℝ
      have hcyc_eq : ∑ j ∈ Finset.range m, fTerm j = cyc1 + cyc2 := by
        rw [← Finset.sum_range_add_sum_Ico fTerm (by omega : j₁ + 1 ≤ m)]
        have h1 : ∑ j ∈ Finset.range (j₁ + 1), fTerm j =
            cyc1 + ⟪b (j₁ + 1) - b 0, xStar⟫_ℝ := by
          dsimp only [cyc1]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hsame : ∑ j ∈ Finset.range j₁, fTerm j =
              ∑ j ∈ Finset.range j₁,
                ⟪b (if j + 1 < j₁ + 1 then j + 1 else 0) - b j, bStar j⟫_ℝ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp [fTerm, (show j + 1 < m by omega), (show j + 1 < j₁ + 1 by omega)]
          rw [hsame]
          simp only [fTerm, (show j₁ + 1 < m by omega), ↓reduceIte, lt_self_iff_false,
            hj₁_x.1, hj₁_x.2]
          rw [inner_sub_left, inner_sub_left, inner_sub_left]
          ring
        have h2 : ∑ j ∈ Finset.Ico (j₁ + 1) m, fTerm j =
            cyc2 + ⟪b 0 - b (j₁ + 1), xStar⟫_ℝ := by
          dsimp only [cyc2]
          rw [Finset.sum_Ico_eq_sum_range]
          have hlen : m - (j₁ + 1) = (m - (j₁ + 1) - 1) + 1 := by omega
          conv_lhs => rw [hlen]
          conv_rhs => enter [1]; rw [hlen]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hsame : ∑ t ∈ Finset.range (m - (j₁ + 1) - 1), fTerm ((j₁ + 1) + t) =
              ∑ t ∈ Finset.range (m - (j₁ + 1) - 1),
                ⟪b ((j₁ + 1) + (if t + 1 < (m - (j₁ + 1) - 1) + 1 then t + 1 else 0)) -
                    b ((j₁ + 1) + t),
                  bStar ((j₁ + 1) + t)⟫_ℝ := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            dsimp only [fTerm]
            split_ifs <;> first | omega | congr 2
          rw [hsame]
          have hlast_idx : (j₁ + 1) + (m - (j₁ + 1) - 1) = m - 1 := by
            have : j₁ < m - 1 := hj₁_lt
            omega
          dsimp only [fTerm]
          split_ifs <;> try omega
          rw [add_zero, hlast_idx, hbm, hbSm, inner_sub_left, inner_sub_left, inner_sub_left]
          ring
        rw [h1, h2]
        have hcancel : ⟪b (j₁ + 1) - b 0, xStar⟫_ℝ + ⟪b 0 - b (j₁ + 1), xStar⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_sub_left]; ring
        linarith
      rw [hcyc_eq] at hsum_m
      by_cases hcyc1_pos : 0 < cyc1
      · rcases eq_or_lt_of_le (Nat.zero_le j₁) with hj₁_zero | hj₁_pos
        · simp [cyc1, ← hj₁_zero] at hcyc1_pos
        · refine ⟨j₁ + 1, b, bStar, by omega, by omega, hbefore, ?_⟩
          have hrew : cyc1 =
              ⟪x - b (j₁ - 1), bStar (j₁ - 1)⟫_ℝ + ⟪b 0 - x, xStar⟫_ℝ +
                ∑ k ∈ Finset.range (j₁ - 1), ⟪b (k + 1) - b k, bStar k⟫_ℝ := by
            have hlen1 : j₁ + 1 = (j₁ - 1 + 1) + 1 := by omega
            have hlast_idx : j₁ - 1 + 1 = j₁ := by omega
            have hmid : ∑ k ∈ Finset.range (j₁ - 1),
                ⟪b (if k + 1 < j₁ + 1 then k + 1 else 0) - b k, bStar k⟫_ℝ =
                ∑ k ∈ Finset.range (j₁ - 1), ⟪b (k + 1) - b k, bStar k⟫_ℝ := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              split_ifs <;> first | omega | rfl
            dsimp only [cyc1]
            conv_lhs => rw [hlen1]
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hlen1]
            split_ifs <;> try omega
            rw [hlast_idx, hj₁_x.1, hj₁_x.2, hmid]
            ring
          have hsub_eq : (j₁ + 1) - 2 = j₁ - 1 := by omega
          rw [hrew] at hcyc1_pos
          rwa [hsub_eq]
      · have hcyc2_pos : 0 < cyc2 := by linarith
        let m' := m - (j₁ + 1)
        have hlast'_idx : (j₁ + 1) + (m' - 1) = m - 1 := by omega
        obtain ⟨r, d, dStar, hr2, hrm', hdA, hd_pos⟩ :=
          ih m' (by omega) (fun t ↦ b ((j₁ + 1) + t)) (fun t ↦ bStar ((j₁ + 1) + t))
            (by omega) (fun t ht ↦ hb_case ((j₁ + 1) + t) (by omega))
            (by rw [hlast'_idx]; exact hbm) (by rw [hlast'_idx]; exact hbSm) hcyc2_pos
        exact ⟨r, d, dStar, hr2, by omega, hdA, hd_pos⟩
    · push Not at hother
      rcases eq_or_lt_of_le (Nat.zero_le (m - 1)) with hm0 | hm_pos
      · have hm_eq1 : m = 1 := by omega
        subst hm_eq1
        simp [hbm] at hsum_m
      · refine ⟨m, b, bStar, by omega, le_rfl, hother, ?_⟩
        have hrew : ∑ j ∈ Finset.range m, fTerm j =
            ⟪x - b (m - 2), bStar (m - 2)⟫_ℝ + ⟪b 0 - x, xStar⟫_ℝ +
              ∑ k ∈ Finset.range (m - 2), ⟪b (k + 1) - b k, bStar k⟫_ℝ := by
          have hm_eq : m = (m - 2 + 1) + 1 := by omega
          have hlast_idx : m - 2 + 1 = m - 1 := by omega
          have hmid : ∑ k ∈ Finset.range (m - 2), fTerm k =
              ∑ k ∈ Finset.range (m - 2), ⟪b (k + 1) - b k, bStar k⟫_ℝ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            dsimp only [fTerm]
            split_ifs <;> first | omega | rfl
          conv_lhs => rw [hm_eq]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          dsimp only [fTerm]
          split_ifs <;> try omega
          rw [hlast_idx, hbm, hbSm, hmid]
          ring
        rwa [hrew] at hsum_m

private lemma exists_single_entry_cycle_of_insert [DecidableEq X] {n : ℕ} (hn : 2 ≤ n)
    {A : X → Set X} (hA : MonotoneOperator.IsKCyclicallyMonotone n A) {x xStar : X}
    (hnot : ¬ MonotoneOperator.IsKCyclicallyMonotone n
      (fun y ↦ if y = x then insert xStar (A x) else A y)) :
    ∃ (a aStar : Fin (n - 1) → X), (∀ k, aStar k ∈ A (a k)) ∧
      0 < ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ := by
  let B : X → Set X := fun y ↦ if y = x then insert xStar (A x) else A y
  rw [isKCyclicallyMonotone_iff_paper hn B] at hnot
  push Not at hnot
  obtain ⟨c, cStar, hcB, hpos⟩ := hnot
  have hc_case : ∀ i : Fin n, cStar i ∈ A (c i) ∨ (c i = x ∧ cStar i = xStar) := fun i ↦ by
    have hi := hcB i; dsimp only [B] at hi
    split_ifs at hi with hcx
    · rcases hi with rfl | hmem
      · exact Or.inr ⟨hcx, rfl⟩
      · exact Or.inl (hcx ▸ hmem)
    · exact Or.inl hi
  have hex_x : ∃ i₀ : Fin n, c i₀ = x ∧ cStar i₀ = xStar := by
    by_contra hall; push Not at hall
    exact absurd ((isKCyclicallyMonotone_iff_paper hn A).mp hA c cStar fun i ↦
      (hc_case i).resolve_right fun h ↦ hall i h.1 h.2) (not_le_of_gt hpos)
  obtain ⟨i₀, hci₀, hcSi₀⟩ := hex_x
  have hi₀ : i₀.val < n := i₀.isLt
  let shift : Fin n → Fin n := fun k ↦
    ⟨(k.val + i₀.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let b : ℕ → X := fun k ↦ c (shift ⟨k % n, Nat.mod_lt _ (by omega)⟩)
  let bStar : ℕ → X := fun k ↦ cStar (shift ⟨k % n, Nat.mod_lt _ (by omega)⟩)
  have hshift_last : shift ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ = i₀ := by
    apply Fin.ext; dsimp only [shift]
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + i₀.val + 1 = i₀.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  have hblast : b (n - 1) = x ∧ bStar (n - 1) = xStar :=
    ⟨by dsimp only [b]; rw [hshift_last, hci₀],
     by dsimp only [bStar]; rw [hshift_last, hcSi₀]⟩
  have hshift_nxt : ∀ k : Fin n,
      shift ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        ⟨((shift k).val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun k ↦ by
    apply Fin.ext; dsimp only [shift]
    have h1 : ((k.val + 1) % n + (i₀.val + 1)) % n = (k.val + 1 + (i₀.val + 1)) % n := by
      rw [Nat.add_mod ((k.val + 1) % n), Nat.mod_mod, ← Nat.add_mod]
    have h2 : ((k.val + i₀.val + 1) % n + 1) % n = (k.val + i₀.val + 1 + 1) % n := by
      rw [Nat.add_mod ((k.val + i₀.val + 1) % n), Nat.mod_mod, ← Nat.add_mod]
    rw [show (k.val + 1) % n + i₀.val + 1 = (k.val + 1) % n + (i₀.val + 1) by omega, h1, h2]
    congr 1; omega
  let hperm : Equiv.Perm (Fin n) :=
    { toFun := shift
      invFun := fun j ↦ ⟨(j.val + (n - 1 - i₀.val)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k ↦ by
        apply Fin.ext; dsimp only [shift]; have hk := k.isLt
        rw [Nat.add_mod ((k.val + i₀.val + 1) % n), Nat.mod_mod, ← Nat.add_mod,
          show k.val + i₀.val + 1 + (n - 1 - i₀.val) = k.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      right_inv := fun j ↦ by
        apply Fin.ext; dsimp only [shift]; have hj := j.isLt
        have heq : (j.val + (n - 1 - i₀.val)) % n + i₀.val + 1 =
            (j.val + (n - 1 - i₀.val)) % n + (i₀.val + 1) := by omega
        rw [heq, Nat.add_mod ((j.val + (n - 1 - i₀.val)) % n) (i₀.val + 1) n, Nat.mod_mod,
          ← Nat.add_mod, show j.val + (n - 1 - i₀.val) + (i₀.val + 1) = j.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  have hb_sum_pos : 0 < ∑ j ∈ Finset.range n,
      ⟪b (if j + 1 < n then j + 1 else 0) - b j, bStar j⟫_ℝ := by
    have hfin : ∑ j ∈ Finset.range n,
        ⟪b (if j + 1 < n then j + 1 else 0) - b j, bStar j⟫_ℝ =
        ∑ k : Fin n,
          ⟪c (shift ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) - c (shift k),
            cStar (shift k)⟫_ℝ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      have hmod1 : (if k.val + 1 < n then k.val + 1 else 0) % n = (k.val + 1) % n := by
        split_ifs with hlt
        · rfl
        · have : k.val + 1 = n := by omega
          rw [this, Nat.mod_self, Nat.zero_mod]
      simp only [b, bStar, hmod1, Nat.mod_eq_of_lt hk]
    rw [hfin]
    have hsum_eq : ∑ k : Fin n,
        ⟪c (shift ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) - c (shift k),
          cStar (shift k)⟫_ℝ =
        ∑ j : Fin n, ⟪c ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - c j, cStar j⟫_ℝ := by
      refine Fintype.sum_equiv hperm
        (fun k ↦ ⟪c (shift ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) - c (shift k),
          cStar (shift k)⟫_ℝ)
        (fun j ↦ ⟪c ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - c j, cStar j⟫_ℝ)
        fun k ↦ ?_
      have hpk : hperm k = shift k := rfl
      rw [hshift_nxt k, ← hpk]
    rwa [hsum_eq]
  obtain ⟨r, d, dStar, hr2, hrn, hdA, hd_pos⟩ :=
    exists_single_entry_cycle_aux n b bStar (by omega)
      (fun j _ ↦ hc_case (shift ⟨j % n, Nat.mod_lt _ (by omega)⟩))
      hblast.1 hblast.2 hb_sum_pos
  let a : Fin (n - 1) → X := fun k ↦ if k.val < n - r then d 0 else d (k.val - (n - r))
  let aStar : Fin (n - 1) → X :=
    fun k ↦ if k.val < n - r then dStar 0 else dStar (k.val - (n - r))
  refine ⟨a, aStar, fun k ↦ ?_, ?_⟩
  · have hk_lt := k.isLt
    dsimp only [a, aStar]
    split_ifs with hk
    · exact hdA 0 (by omega)
    · exact hdA (k.val - (n - r)) (by omega)
  · have ha0 : a ⟨0, by omega⟩ = d 0 := by
      dsimp only [a]; split_ifs <;> simp
    have halast : a ⟨n - 2, by omega⟩ = d (r - 2) := by
      dsimp only [a]
      split_ifs <;> try omega
      congr 1; omega
    have haSlast : aStar ⟨n - 2, by omega⟩ = dStar (r - 2) := by
      dsimp only [aStar]
      split_ifs <;> try omega
      congr 1; omega
    have hsum_pad : ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ j ∈ Finset.range (r - 2), ⟪d (j + 1) - d j, dStar j⟫_ℝ := by
      have hrew_lhs : ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
          ∑ k : Fin (n - 2),
            (if hk : k.val < n - 2 then
              ⟪a ⟨k.val + 1, by omega⟩ - a ⟨k.val, by omega⟩, aStar ⟨k.val, by omega⟩⟫_ℝ
            else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
      rw [hrew_lhs,
        Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n - 2 then
          ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ else 0),
        ← Finset.sum_range_add_sum_Ico _ (by omega : n - r ≤ n - 2)]
      have hzero : ∑ k ∈ Finset.range (n - r),
          (if hk : k < n - 2 then
            ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [dite_eq_left (by omega : k < n - 2)]
        by_cases hk1 : k + 1 < n - r
        · simp [a, hk, hk1]
        · have heq : k + 1 - (n - r) = 0 := by omega
          simp [a, hk, hk1, heq]
      rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range, show n - 2 - (n - r) = r - 2 by omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [dite_eq_left (by omega : (n - r) + j < n - 2)]
      have h1 : ¬ ((n - r) + j + 1 < n - r) := by omega
      have h2 : ¬ ((n - r) + j < n - r) := by omega
      have heq1 : (n - r) + j + 1 - (n - r) = j + 1 := by omega
      have heq2 : (n - r) + j - (n - r) = j := by omega
      simp [a, aStar, h1, h2, heq1, heq2]
    rw [ha0, halast, haSlast, hsum_pad]
    exact hd_pos

/-- Second half of Fact 7.1 ([BBBRW, Corollary 2.8]): if $A$ is maximally $n$-cyclically monotone
($n \ge 2$) and $x^* \notin A x$, then $F_{A, n}(x, x^*) > \langle x, x^* \rangle$. -/
theorem inner_lt_fitzpatrickOrder_of_notMem {n : ℕ} (hn : 2 ≤ n) {A : X → Set X}
    (hA : IsMaximalKCyclicallyMonotone n A) {x xStar : X} (hx : xStar ∉ A x) :
    (⟪x, xStar⟫_ℝ : EReal) < fitzpatrickOrder n A x xStar := by
  classical
  let B : X → Set X := fun y ↦ if y = x then insert xStar (A x) else A y
  have hAB : ∀ y, A y ⊆ B y := fun y ↦ by
    dsimp only [B]; split_ifs with hy
    · subst hy; exact Set.subset_insert _ _
    · exact Subset.rfl
  have hBne : B ≠ A := fun hBA ↦ hx (by
    have hmem : xStar ∈ B x := by simp [B]
    rwa [hBA] at hmem)
  have hnot : ¬ MonotoneOperator.IsKCyclicallyMonotone n B :=
    fun hB ↦ hBne (hA.2 B hAB hB)
  obtain ⟨a, aStar, ha, hpos⟩ := exists_single_entry_cycle_of_insert hn hA.1 hnot
  refine lt_of_lt_of_le ?_ (le_fitzpatrickOrder hn x xStar ha)
  rw [EReal.coe_lt_coe_iff]
  linarith

/-- Complete graph characterization for maximally $n$-cyclically monotone operators
(Fact 7.1, [BBBRW, Corollary 2.8]): for $n \ge 2$,
$F_{A, n}(x, x^*) = \langle x, x^* \rangle \iff x^* \in A x$. -/
theorem fitzpatrickOrder_eq_inner_iff {n : ℕ} (hn : 2 ≤ n) {A : X → Set X}
    (hA : IsMaximalKCyclicallyMonotone n A) (x xStar : X) :
    fitzpatrickOrder n A x xStar = (⟪x, xStar⟫_ℝ : EReal) ↔ xStar ∈ A x :=
  ⟨fun heq ↦ by_contra fun hnot ↦
    ne_of_gt (inner_lt_fitzpatrickOrder_of_notMem hn hA hnot) heq,
   fitzpatrickOrder_eq_inner_of_mem hn hA.1⟩

/-- Monotonicity of the Fitzpatrick functions of order $n$ ([BBBRW, Remark 2.10],
): $F_{A, m}(x, x^*) \le F_{A, n}(x, x^*)$ whenever $2 \le m \le n$. -/
theorem fitzpatrickOrder_mono {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (A : X → Set X) (x xStar : X) :
    fitzpatrickOrder m A x xStar ≤ fitzpatrickOrder n A x xStar := by
  have hn : 2 ≤ n := le_trans hm hmn
  rw [fitzpatrickOrder_le_iff hm]
  intro a aStar ha
  let b : Fin (n - 1) → X :=
    fun k ↦ if k.val < n - m then a ⟨0, by omega⟩ else a ⟨k.val - (n - m), by
      have := k.isLt; omega⟩
  let bStar : Fin (n - 1) → X :=
    fun k ↦ if k.val < n - m then aStar ⟨0, by omega⟩ else aStar ⟨k.val - (n - m), by
      have := k.isLt; omega⟩
  have hb : ∀ k : Fin (n - 1), bStar k ∈ A (b k) := fun k ↦ by
    dsimp only [b, bStar]
    split_ifs <;> exact ha _
  have hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
    dsimp only [b]
    split_ifs <;> first | (congr 1; ext; dsimp; omega) | rfl
  have hblast : b ⟨n - 2, by omega⟩ = a ⟨m - 2, by omega⟩ := by
    dsimp only [b]
    split_ifs with h
    · omega
    · congr 1; ext; dsimp; omega
  have hbSlast : bStar ⟨n - 2, by omega⟩ = aStar ⟨m - 2, by omega⟩ := by
    dsimp only [bStar]
    split_ifs with h
    · omega
    · congr 1; ext; dsimp; omega
  have hsum : ∑ k : Fin (n - 2),
      ⟪b ⟨k.val + 1, by have := k.isLt; omega⟩ - b ⟨k.val, by have := k.isLt; omega⟩,
        bStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ∑ j : Fin (m - 2),
        ⟪a ⟨j.val + 1, by have := j.isLt; omega⟩ - a ⟨j.val, by have := j.isLt; omega⟩,
          aStar ⟨j.val, by have := j.isLt; omega⟩⟫_ℝ := by
    have hrew_lhs : ∑ k : Fin (n - 2),
        ⟪b ⟨k.val + 1, by have := k.isLt; omega⟩ - b ⟨k.val, by have := k.isLt; omega⟩,
          bStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k : Fin (n - 2),
          (if hk : k.val < n - 2 then
            ⟪b ⟨k.val + 1, by omega⟩ - b ⟨k.val, by omega⟩, bStar ⟨k.val, by omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
    rw [hrew_lhs,
      Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n - 2 then
        ⟪b ⟨k + 1, by omega⟩ - b ⟨k, by omega⟩, bStar ⟨k, by omega⟩⟫_ℝ else 0),
      ← Finset.sum_range_add_sum_Ico _ (by omega : n - m ≤ n - 2)]
    have hzero : ∑ k ∈ Finset.range (n - m),
        (if hk : k < n - 2 then
          ⟪b ⟨k + 1, by omega⟩ - b ⟨k, by omega⟩, bStar ⟨k, by omega⟩⟫_ℝ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left (by omega : k < n - 2)]
      by_cases hk1 : k + 1 < n - m
      · simp [b, hk, hk1]
      · have heq : k + 1 - (n - m) = 0 := by omega
        simp [b, hk, hk1, heq]
    rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range, show n - 2 - (n - m) = m - 2 by omega]
    have hrew_rhs : ∑ j : Fin (m - 2),
        ⟪a ⟨j.val + 1, by have := j.isLt; omega⟩ - a ⟨j.val, by have := j.isLt; omega⟩,
          aStar ⟨j.val, by have := j.isLt; omega⟩⟫_ℝ =
        ∑ j : Fin (m - 2),
          (if hj : j.val < m - 2 then
            ⟪a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩, aStar ⟨j.val, by omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.isLt]
    rw [hrew_rhs,
      Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < m - 2 then
        ⟪a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩, aStar ⟨j, by omega⟩⟫_ℝ else 0)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [dite_eq_left (by omega : (n - m) + j < n - 2), dite_eq_left hj]
    have h1 : ¬ ((n - m) + j + 1 < n - m) := by omega
    have h2 : ¬ ((n - m) + j < n - m) := by omega
    have heq1 : (n - m) + j + 1 - (n - m) = j + 1 := by omega
    have heq2 : (n - m) + j - (n - m) = j := by omega
    simp [b, bStar, h1, h2, heq1, heq2]
  have hterm : ((⟪x, xStar⟫_ℝ + ⟪x - a ⟨m - 2, by omega⟩, aStar ⟨m - 2, by omega⟩⟫_ℝ +
      ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
      ∑ k : Fin (m - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) =
      ((⟪x, xStar⟫_ℝ + ⟪x - b ⟨n - 2, by omega⟩, bStar ⟨n - 2, by omega⟩⟫_ℝ +
        ⟪b ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪b ⟨k.val + 1, by have := k.isLt; omega⟩ - b ⟨k.val, by have := k.isLt; omega⟩,
            bStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) := by
    rw [hb0, hblast, hbSlast, hsum]
  rw [hterm]
  exact le_fitzpatrickOrder hn x xStar hb

/-- Inner-product lower bound for order-$n$ Fitzpatrick functions of a maximally monotone operator
([BBBRW, Remark 2.10], ): $\langle x, x^* \rangle \le F_{A, n}(x, x^*)$ for
all $n \ge 2$. -/
theorem inner_le_fitzpatrickOrder {n : ℕ} (hn : 2 ≤ n) {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x xStar : X) :
    (⟪x, xStar⟫_ℝ : EReal) ≤ fitzpatrickOrder n A x xStar := by
  calc (⟪x, xStar⟫_ℝ : EReal) ≤ MonotoneOperator.fitzpatrick A x xStar :=
        hA.inner_le_fitzpatrick x xStar
    _ = fitzpatrickOrder 2 A x xStar := (fitzpatrickOrder_two_eq_fitzpatrick A x xStar).symm
    _ ≤ fitzpatrickOrder n A x xStar := fitzpatrickOrder_mono le_rfl hn A x xStar

/-- Convergence of the monotone sequence $F_{A, n}(x, x^*) \to F_{A, \infty}(x, x^*)$ as
$n \to \infty$ ([BBBRW, Remark 2.10], ). -/
theorem tendsto_fitzpatrickOrder_atTop (A : X → Set X) (x xStar : X) :
    Tendsto (fun n ↦ fitzpatrickOrder n A x xStar) atTop (𝓝 (fitzpatrickOrderInf A x xStar)) := by
  have hmono : Monotone (fun n ↦ fitzpatrickOrder n A x xStar) := fun m n hmn ↦ by
    dsimp only
    by_cases hm : 2 ≤ m
    · exact fitzpatrickOrder_mono hm hmn A x xStar
    · rw [fitzpatrickOrder_def, dite_eq_right fun h ↦ absurd h hm]
      exact bot_le
  have hsup : (⨆ n : ℕ, fitzpatrickOrder n A x xStar) = fitzpatrickOrderInf A x xStar := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      by_cases hn : 2 ≤ n
      · exact fitzpatrickOrder_le_fitzpatrickOrderInf hn A x xStar
      · rw [fitzpatrickOrder_def, dite_eq_right fun h ↦ absurd h hn]
        exact bot_le
    · rw [fitzpatrickOrderInf_le_iff]
      intro n _
      exact le_iSup (fun n ↦ fitzpatrickOrder n A x xStar) n
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

/-- Upper bound in  ([BBBRW, Theorem 3.5]): for
$f : X \to \overline{\mathbb{R}}$, $F_{\partial f, \infty}(x, x^*) \le f(x) + f^*(x^*)$. -/
theorem fitzpatrickOrderInf_subdifferential_le_add_fenchelConjugate
    (f : X → EReal) (x xStar : X) :
    fitzpatrickOrderInf (TauCeti.subdifferential (innerₗ X) f) x xStar ≤
      f x + TauCeti.fenchelConjugate (innerₗ X) f xStar := by
  rw [fitzpatrickOrderInf_le_iff]
  intro n hn
  rw [fitzpatrickOrder_le_iff hn]
  intro a aStar ha
  have hsub : ∀ k : Fin (n - 1), ∀ z : X,
      f (a k) + ((⟪z - a k, aStar k⟫_ℝ : ℝ) : EReal) ≤ f z := fun k z ↦ by
    have hk := (TauCeti.mem_subdifferential_iff (innerₗ X)).mp (ha k)
    simpa only [innerₗ_apply_apply, real_inner_comm] using hk.2.2 z
  have ha0_bot : f (a ⟨0, by omega⟩) ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) (ha ⟨0, by omega⟩)
  have ha0_top : f (a ⟨0, by omega⟩) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ X) (ha ⟨0, by omega⟩)
  have hfy : ((⟪a ⟨0, by omega⟩, xStar⟫_ℝ : ℝ) : EReal) ≤
      f (a ⟨0, by omega⟩) + TauCeti.fenchelConjugate (innerₗ X) f xStar := by
    have := TauCeti.le_add_fenchelConjugate (innerₗ X) ha0_bot
      (TauCeti.fenchelConjugate_ne_bot (innerₗ X) ha0_top xStar)
    simpa only [innerₗ_apply_apply] using this
  have hchain : ∀ k : ℕ, (hk : k < n - 1) →
      f (a ⟨0, by omega⟩) +
        ((∑ j ∈ Finset.range k,
          if hj : j < n - 2 then
            ⟪a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩, aStar ⟨j, by omega⟩⟫_ℝ
          else 0 : ℝ) : EReal) ≤ f (a ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep := hsub ⟨j, by omega⟩ (a ⟨j + 1, hj⟩)
      rw [Finset.sum_range_succ, EReal.coe_add, ← add_assoc,
        dite_eq_left (by omega : j < n - 2)]
      exact (add_le_add_left hprev _).trans hstep
  have hfull := hchain (n - 2) (by omega)
  have hlast_step := hsub ⟨n - 2, by omega⟩ x
  have hid_sum : ∑ k : Fin (n - 2),
      ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
        aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ∑ k ∈ Finset.range (n - 2),
        if hk : k < n - 2 then
          ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
        else 0 := by
    have hrew : ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k : Fin (n - 2),
          (if hk : k.val < n - 2 then
            ⟪a ⟨k.val + 1, by omega⟩ - a ⟨k.val, by omega⟩, aStar ⟨k.val, by omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
    rw [hrew,
      Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n - 2 then
        ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ else 0)]
  have hid_inner : ⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
      ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
      ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ⟪a ⟨0, by omega⟩, xStar⟫_ℝ +
        ((∑ k ∈ Finset.range (n - 2),
          if hk : k < n - 2 then
            ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
          else 0) +
          ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ) := by
    rw [← hid_sum, inner_sub_left, inner_sub_left]; ring
  rw [hid_inner, EReal.coe_add, EReal.coe_add]
  calc ((⟪a ⟨0, by omega⟩, xStar⟫_ℝ : ℝ) : EReal) +
        (((∑ k ∈ Finset.range (n - 2),
            if hk : k < n - 2 then
              ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
            else 0 : ℝ) : EReal) +
          ((⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ : ℝ) : EReal))
      ≤ (f (a ⟨0, by omega⟩) + TauCeti.fenchelConjugate (innerₗ X) f xStar) +
          (((∑ k ∈ Finset.range (n - 2),
              if hk : k < n - 2 then
                ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
              else 0 : ℝ) : EReal) +
            ((⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ : ℝ) : EReal)) :=
        add_le_add_left hfy _
    _ = (f (a ⟨0, by omega⟩) +
          ((∑ k ∈ Finset.range (n - 2),
              if hk : k < n - 2 then
                ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
              else 0 : ℝ) : EReal) +
          ((⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ : ℝ) : EReal)) +
          TauCeti.fenchelConjugate (innerₗ X) f xStar := by ac_rfl
    _ ≤ (f (a ⟨n - 2, by omega⟩) +
          ((⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ : ℝ) : EReal)) +
          TauCeti.fenchelConjugate (innerₗ X) f xStar :=
        add_le_add_left (add_le_add_left hfull _) _
    _ ≤ f x + TauCeti.fenchelConjugate (innerₗ X) f xStar :=
        add_le_add_left hlast_step _

private lemma isProper_of_inGamma0 {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) : TauCeti.IsProper f :=
  TauCeti.isProper_iff.mpr ⟨hf.1.1, hf.1.2⟩

private lemma moreauEnvelope_antitone_param [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {τ τ₀ : ℝ≥0} (hτ : 0 < τ) (hτ_le : τ ≤ τ₀) (x : X) :
    TauCeti.moreauEnvelope f τ₀ x ≤ TauCeti.moreauEnvelope f τ x := by
  have hφ : TauCeti.IsProper f := isProper_of_inGamma0 hf
  have hτ₀ : 0 < τ₀ := lt_of_lt_of_le hτ hτ_le
  set p := TauCeti.proximalMap f τ x
  have hp_top : f p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hf.2.2 hf.2.1 hτ x
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ hf.2.2 hf.2.1 hτ x]
  refine (TauCeti.moreauEnvelope_le_toReal_add_div hφ hf.2.2 hf.2.1 hτ₀ x hp_top).trans ?_
  have hdiv : ‖x - p‖ ^ 2 / (2 * (τ₀ : ℝ)) ≤ ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hτ_le) (by norm_num))
  linarith

private lemma exists_tau_lt_moreauEnvelope [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x : X} {M : ℝ} (hMx : (M : EReal) < f x) :
    ∃ τ : ℝ≥0, 0 < τ ∧ M < TauCeti.moreauEnvelope f τ x := by
  have hφ : TauCeti.IsProper f := isProper_of_inGamma0 hf
  have hlsc := hf.2.1
  have hconv := hf.2.2
  set E₁ := TauCeti.moreauEnvelope f 1 x
  set g₁ := (1 : ℝ)⁻¹ • (x - TauCeti.proximalMap f 1 x)
  have hlin_lb : ∀ z : X, f z ≠ ⊤ → E₁ - ‖g₁‖ * ‖x - z‖ ≤ (f z).toReal := by
    intro z hz
    have h1 := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc zero_lt_one z hz
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at h1
    have h2 := TauCeti.div_norm_sub_proximalMap_sq_le_moreauEnvelope_sub hφ hconv hlsc zero_lt_one
      x (z - x)
    rw [add_sub_cancel] at h2
    simp only [NNReal.coe_one] at h2
    have hsq_nonneg : 0 ≤
        ‖(x - TauCeti.proximalMap f 1 x) - (z - TauCeti.proximalMap f 1 z)‖ ^ 2 /
          (2 * (1 : ℝ)) := by positivity
    have hcs : -⟪g₁, z - x⟫_ℝ ≤ ‖g₁‖ * ‖x - z‖ := by
      calc -⟪g₁, z - x⟫_ℝ ≤ |⟪g₁, z - x⟫_ℝ| := neg_le_abs _
        _ ≤ ‖g₁‖ * ‖z - x‖ := abs_real_inner_le_norm g₁ (z - x)
        _ = ‖g₁‖ * ‖x - z‖ := by rw [norm_sub_rev]
    dsimp only [E₁, g₁] at hcs ⊢
    linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((hlsc.isOpen_preimage (M : EReal)).mem_nhds hMx)
  by_cases hnear : ∃ z₀ : X, f z₀ ≠ ⊤ ∧ dist z₀ x < r / 2
  · obtain ⟨z₀, hz₀_top, hz₀_dist⟩ := hnear
    have hz₀_norm : ‖x - z₀‖ < r / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hz₀_dist
    let C := |(f z₀).toReal - E₁| + 1
    let τ_real := min (1 : ℝ) (min (r / (4 * (‖g₁‖ + 1))) (r ^ 2 / (16 * C)))
    have hτ_pos : 0 < τ_real := by
      dsimp only [τ_real]
      positivity
    let τ : ℝ≥0 := ⟨τ_real, le_of_lt hτ_pos⟩
    have hτ_nn : (0 : ℝ≥0) < τ := NNReal.coe_pos.1 hτ_pos
    refine ⟨τ, hτ_nn, ?_⟩
    set p := TauCeti.proximalMap f τ x
    have hp_top : f p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ_nn x
    have hp_env := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ_nn x
    have hp_ub := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ_nn x hz₀_top
    have hp_lin := hlin_lb p hp_top
    have hp_norm_lt : ‖x - p‖ < r := by
      by_contra hge
      push Not at hge
      have hτ_le1 : (τ : ℝ) ≤ 1 := min_le_left _ _
      have hτ_le2 : (τ : ℝ) ≤ r / (4 * (‖g₁‖ + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hτ_le3 : (τ : ℝ) ≤ r ^ 2 / (16 * C) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2τ_mul : 2 * (τ : ℝ) * ((f z₀).toReal - E₁) ≤ r ^ 2 / 8 := by
        have hC_pos : 0 < C := by dsimp only [C]; positivity
        have h1 : (f z₀).toReal - E₁ ≤ C :=
          (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
        have h2 : 2 * (τ : ℝ) * ((f z₀).toReal - E₁) ≤ 2 * (r ^ 2 / (16 * C)) * C := by
          nlinarith [show (0 : ℝ) < τ from hτ_pos]
        have h3 : 2 * (r ^ 2 / (16 * C)) * C = r ^ 2 / 8 := by field_simp; ring
        linarith
      have h2τ_g : 2 * (τ : ℝ) * ‖g₁‖ ≤ r / 2 := by
        have h1 : 2 * (τ : ℝ) * ‖g₁‖ ≤ 2 * (r / (4 * (‖g₁‖ + 1))) * (‖g₁‖ + 1) := by
          nlinarith [norm_nonneg g₁, show (0 : ℝ) < τ from hτ_pos]
        have h2 : 2 * (r / (4 * (‖g₁‖ + 1))) * (‖g₁‖ + 1) = r / 2 := by field_simp; ring
        linarith
      have hsq_bound : ‖x - p‖ ^ 2 ≤
          2 * (τ : ℝ) * ((f z₀).toReal - E₁ + ‖g₁‖ * ‖x - p‖) + ‖x - z₀‖ ^ 2 := by
        have hdiv_le : (f p).toReal + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
            (f z₀).toReal + ‖x - z₀‖ ^ 2 / (2 * (τ : ℝ)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * (τ : ℝ))
        have hne0 : (2 * (τ : ℝ)) ≠ 0 := by positivity
        have hmul_eq : 2 * (τ : ℝ) * ((f p).toReal + ‖x - p‖ ^ 2 / (2 * (τ : ℝ))) =
            2 * (τ : ℝ) * (f p).toReal + ‖x - p‖ ^ 2 := by field_simp
        have hmul_eq2 : 2 * (τ : ℝ) * ((f z₀).toReal + ‖x - z₀‖ ^ 2 / (2 * (τ : ℝ))) =
            2 * (τ : ℝ) * (f z₀).toReal + ‖x - z₀‖ ^ 2 := by field_simp
        rw [hmul_eq, hmul_eq2] at hmul
        nlinarith [show (0 : ℝ) < τ from hτ_pos]
      have hz₀_sq : ‖x - z₀‖ ^ 2 < r ^ 2 / 4 := by nlinarith [norm_nonneg (x - z₀)]
      nlinarith
    have hp_dist : dist p x < r := by simpa [dist_eq_norm, norm_sub_rev] using hp_norm_lt
    have hMp : (M : EReal) < f p := hr_ball hp_dist
    have hM_real : M < (f p).toReal := by
      rw [← EReal.coe_toReal hp_top (hf.1.1 p), EReal.coe_lt_coe_iff] at hMp
      exact hMp
    have hnonneg : 0 ≤ ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    linarith
  · push Not at hnear
    let K := max (1 : ℝ) ((M + 1 - E₁) / (r / 2))
    let τ_real := r / (4 * (‖g₁‖ + K))
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hτ_pos : 0 < τ_real := by dsimp only [τ_real]; positivity
    let τ : ℝ≥0 := ⟨τ_real, le_of_lt hτ_pos⟩
    have hτ_nn : (0 : ℝ≥0) < τ := NNReal.coe_pos.1 hτ_pos
    refine ⟨τ, hτ_nn, ?_⟩
    set p := TauCeti.proximalMap f τ x
    have hp_top : f p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ_nn x
    have hp_env := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ_nn x
    have hp_lin := hlin_lb p hp_top
    have hp_far : r / 2 ≤ ‖x - p‖ := by
      have := hnear p hp_top
      simpa [dist_eq_norm, norm_sub_rev] using this
    have h2τ_le : 2 * (τ : ℝ) * (‖g₁‖ + K) = r / 2 := by
      have hτ_val : (τ : ℝ) = r / (4 * (‖g₁‖ + K)) := rfl
      rw [hτ_val]; field_simp; ring
    have hdiv_ge : (‖g₁‖ + K) * ‖x - p‖ ≤ ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (τ : ℝ))]
      nlinarith [norm_nonneg (x - p)]
    have hK_ge : M + 1 ≤ E₁ + K * (r / 2) := by
      have h1 : (M + 1 - E₁) / (r / 2) ≤ K := le_max_right _ _
      rw [div_le_iff₀ (by positivity : 0 < r / 2)] at h1
      linarith
    nlinarith

private lemma polygonal_riemann_fitzpatrick_bound [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x xStar y : X) (hy : f y ≠ ⊤)
    {τ : ℝ≥0} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    ((TauCeti.moreauEnvelope f τ x - (f y).toReal + ⟪y, xStar⟫_ℝ -
        2 * (τ : ℝ) * ‖xStar‖ ^ 2 -
        ‖x - (y - (τ : ℝ) • xStar)‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) : ℝ) : EReal) ≤
      fitzpatrickOrder (N + 1) (TauCeti.subdifferential (innerₗ X) f) x xStar := by
  have hφ : TauCeti.IsProper f := isProper_of_inGamma0 hf
  have hlsc := hf.2.1
  have hconv := hf.2.2
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  let z₀ : X := y - (τ : ℝ) • xStar
  let h : X := ((N : ℝ)⁻¹) • (x - z₀)
  let z : ℕ → X := fun k ↦ z₀ + (k : ℝ) • h
  have hz_zero : z 0 = z₀ := by simp [z]
  have hz_N : z N = x := by
    dsimp only [z, h]
    rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hN_pos), one_smul, add_sub_cancel]
  have hz_succ : ∀ k : ℕ, z (k + 1) = z k + h := fun k ↦ by
    dsimp only [z]
    push_cast
    rw [add_smul, one_smul, add_assoc]
  let a : Fin N → X := fun k ↦ TauCeti.proximalMap f τ (z k.val)
  let aStar : Fin N → X := fun k ↦ ((τ : ℝ)⁻¹) • (z k.val - a k)
  have ha : ∀ k : Fin N, aStar k ∈ TauCeti.subdifferential (innerₗ X) f (a k) := fun k ↦
    TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ (z k.val)
  have hza : ∀ k : Fin N, z k.val = a k + (τ : ℝ) • aStar k := fun k ↦ by
    dsimp only [aStar]
    rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hτ_pos), one_smul, add_sub_cancel]
  have hstep_env : ∀ k : ℕ,
      TauCeti.moreauEnvelope f τ (z (k + 1)) - TauCeti.moreauEnvelope f τ (z k) ≤
        ⟪((τ : ℝ)⁻¹) • (z k - TauCeti.proximalMap f τ (z k)), h⟫_ℝ +
          ‖h‖ ^ 2 / (2 * (τ : ℝ)) := fun k ↦ by
    rw [hz_succ k]
    linarith [TauCeti.moreauEnvelope_sub_le_div_norm_sq hφ hconv hlsc hτ (z k) h]
  have htele_env : TauCeti.moreauEnvelope f τ x - TauCeti.moreauEnvelope f τ z₀ ≤
      (∑ k ∈ Finset.range N,
        ⟪((τ : ℝ)⁻¹) • (z k - TauCeti.proximalMap f τ (z k)), h⟫_ℝ) +
        (N : ℝ) * (‖h‖ ^ 2 / (2 * (τ : ℝ))) := by
    have htele_k : ∀ k : ℕ,
        TauCeti.moreauEnvelope f τ (z k) - TauCeti.moreauEnvelope f τ z₀ ≤
          (∑ j ∈ Finset.range k,
            ⟪((τ : ℝ)⁻¹) • (z j - TauCeti.proximalMap f τ (z j)), h⟫_ℝ) +
            (k : ℝ) * (‖h‖ ^ 2 / (2 * (τ : ℝ))) := fun k ↦ by
      induction k with
      | zero => simp [hz_zero]
      | succ m ih =>
        have hs := hstep_env m
        rw [Finset.sum_range_succ]
        push_cast
        linarith
    simpa only [hz_N] using htele_k N
  have hnorm_h_sq : (N : ℝ) * (‖h‖ ^ 2 / (2 * (τ : ℝ))) =
      ‖x - z₀‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) := by
    dsimp only [h]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    field_simp
  have hz₀_env : TauCeti.moreauEnvelope f τ z₀ ≤ (f y).toReal + (τ : ℝ) * ‖xStar‖ ^ 2 / 2 := by
    have hle := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ z₀ hy
    have hnorm : ‖z₀ - y‖ ^ 2 = ((τ : ℝ) * ‖xStar‖) ^ 2 := by
      dsimp only [z₀]
      rw [show y - (τ : ℝ) • xStar - y = -((τ : ℝ) • xStar) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg (le_of_lt hτ_pos)]
    rw [hnorm] at hle
    have hdiv : ((τ : ℝ) * ‖xStar‖) ^ 2 / (2 * (τ : ℝ)) = (τ : ℝ) * ‖xStar‖ ^ 2 / 2 := by
      field_simp
    linarith
  have hsum_h : (∑ k ∈ Finset.range N,
      ⟪((τ : ℝ)⁻¹) • (z k - TauCeti.proximalMap f τ (z k)), h⟫_ℝ) ≤
      ⟪x - a ⟨N - 1, by omega⟩, aStar ⟨N - 1, by omega⟩⟫_ℝ +
        (∑ k ∈ Finset.range (N - 1),
          if hk : k < N - 1 then
            ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
          else 0) -
        (τ : ℝ) * ‖aStar ⟨0, by omega⟩‖ ^ 2 / 2 := by
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => enter [1]; rw [hN_eq]
    rw [Finset.sum_range_succ]
    have hlast_term :
        ⟪((τ : ℝ)⁻¹) • (z (N - 1) - TauCeti.proximalMap f τ (z (N - 1))), h⟫_ℝ =
          ⟪x - a ⟨N - 1, by omega⟩, aStar ⟨N - 1, by omega⟩⟫_ℝ -
            (τ : ℝ) * ‖aStar ⟨N - 1, by omega⟩‖ ^ 2 := by
      have hz_last : x = z (N - 1) + h := by
        calc x = z N := hz_N.symm
          _ = z ((N - 1) + 1) := by conv_lhs => rw [hN_eq]
          _ = z (N - 1) + h := hz_succ (N - 1)
      have hh_eq : h = x - z (N - 1) := by rw [hz_last, add_sub_cancel_left]
      have hza_last := hza ⟨N - 1, by omega⟩
      have haS_last : ((τ : ℝ)⁻¹) • (z (N - 1) - TauCeti.proximalMap f τ (z (N - 1))) =
          aStar ⟨N - 1, by omega⟩ := rfl
      rw [haS_last, hh_eq, hza_last,
        show x - (a ⟨N - 1, by omega⟩ + (τ : ℝ) • aStar ⟨N - 1, by omega⟩) =
          (x - a ⟨N - 1, by omega⟩) - (τ : ℝ) • aStar ⟨N - 1, by omega⟩ by abel]
      conv_lhs => rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
    have hmid_le : (∑ k ∈ Finset.range (N - 1),
        ⟪((τ : ℝ)⁻¹) • (z k - TauCeti.proximalMap f τ (z k)), h⟫_ℝ) ≤
        (∑ k ∈ Finset.range (N - 1),
          if hk : k < N - 1 then
            ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
          else 0) +
        ((τ : ℝ) * ‖aStar ⟨N - 1, by omega⟩‖ ^ 2 / 2 -
          (τ : ℝ) * ‖aStar ⟨0, by omega⟩‖ ^ 2 / 2) := by
      have htele_star : ∀ m : ℕ, (hm : m ≤ N - 1) →
          (∑ k ∈ Finset.range m,
            ⟪((τ : ℝ)⁻¹) • (z k - TauCeti.proximalMap f τ (z k)), h⟫_ℝ) ≤
          (∑ k ∈ Finset.range m,
            if hk : k < N - 1 then
              ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
            else 0) +
          ((τ : ℝ) * ‖aStar ⟨m, by omega⟩‖ ^ 2 / 2 - (τ : ℝ) * ‖aStar ⟨0, by omega⟩‖ ^ 2 / 2) := by
        intro m hm
        induction m with
        | zero => simp
        | succ j ih =>
          have hprev := ih (by omega)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, dite_eq_left (by omega : j < N - 1)]
          have hh_j : h = z (j + 1) - z j := by rw [hz_succ j, add_sub_cancel_left]
          have haS_j : ((τ : ℝ)⁻¹) • (z j - TauCeti.proximalMap f τ (z j)) =
              aStar ⟨j, by omega⟩ := rfl
          have hdiff_z : z (j + 1) - z j =
              (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩) +
                (τ : ℝ) • (aStar ⟨j + 1, by omega⟩ - aStar ⟨j, by omega⟩) := by
            rw [hza ⟨j + 1, by omega⟩, hza ⟨j, by omega⟩]; module
          have hinner_j : ⟪aStar ⟨j, by omega⟩, h⟫_ℝ =
              ⟪a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩, aStar ⟨j, by omega⟩⟫_ℝ +
                (τ : ℝ) *
                  ⟪aStar ⟨j + 1, by omega⟩ - aStar ⟨j, by omega⟩, aStar ⟨j, by omega⟩⟫_ℝ := by
            rw [hh_j, hdiff_z, inner_add_right, real_inner_smul_right,
              real_inner_comm (aStar ⟨j, by omega⟩) (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩),
              real_inner_comm (aStar ⟨j, by omega⟩) (aStar ⟨j + 1, by omega⟩ - aStar ⟨j, by omega⟩)]
          have hsq_j : ⟪aStar ⟨j + 1, by omega⟩ - aStar ⟨j, by omega⟩, aStar ⟨j, by omega⟩⟫_ℝ ≤
              ‖aStar ⟨j + 1, by omega⟩‖ ^ 2 / 2 - ‖aStar ⟨j, by omega⟩‖ ^ 2 / 2 := by
            have hid := norm_sub_sq_real (aStar ⟨j + 1, by omega⟩) (aStar ⟨j, by omega⟩)
            have hnonneg : 0 ≤ ‖aStar ⟨j + 1, by omega⟩ - aStar ⟨j, by omega⟩‖ ^ 2 := sq_nonneg _
            rw [inner_sub_left, real_inner_self_eq_norm_sq]
            linarith
          rw [haS_j, hinner_j]
          nlinarith
      exact htele_star (N - 1) le_rfl
    have hnonneg_last : 0 ≤ (τ : ℝ) * ‖aStar ⟨N - 1, by omega⟩‖ ^ 2 / 2 := by positivity
    linarith
  have hy_inner : ⟪y, xStar⟫_ℝ - (τ : ℝ) * ‖aStar ⟨0, by omega⟩‖ ^ 2 / 2 ≤
      ⟪x, xStar⟫_ℝ + ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ + 3 * (τ : ℝ) * ‖xStar‖ ^ 2 / 2 := by
    have hy_eq : y = a ⟨0, by omega⟩ + (τ : ℝ) • aStar ⟨0, by omega⟩ + (τ : ℝ) • xStar := by
      have hz0 := hza ⟨0, by omega⟩
      dsimp only [z] at hz0
      simp only [Nat.cast_zero, zero_smul, add_zero] at hz0
      dsimp only [z₀] at hz0
      calc y = (y - (τ : ℝ) • xStar) + (τ : ℝ) • xStar := by abel
        _ = a ⟨0, by omega⟩ + (τ : ℝ) • aStar ⟨0, by omega⟩ + (τ : ℝ) • xStar := by rw [hz0]
    have hcs_sq : (τ : ℝ) * ⟪aStar ⟨0, by omega⟩, xStar⟫_ℝ -
        (τ : ℝ) * ‖aStar ⟨0, by omega⟩‖ ^ 2 / 2 ≤ (τ : ℝ) * ‖xStar‖ ^ 2 / 2 := by
      have hid := norm_sub_sq_real xStar (aStar ⟨0, by omega⟩)
      have hnonneg : 0 ≤ ‖xStar - aStar ⟨0, by omega⟩‖ ^ 2 := sq_nonneg _
      rw [real_inner_comm]
      nlinarith
    have ha0_split :
        ⟪a ⟨0, by omega⟩, xStar⟫_ℝ = ⟪x, xStar⟫_ℝ + ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hy_eq, inner_add_left, inner_add_left, real_inner_smul_left (aStar ⟨0, by omega⟩),
      real_inner_smul_left xStar, real_inner_self_eq_norm_sq, ha0_split]
    linarith
  have hsum_fin : ∑ k : Fin (N + 1 - 2),
      ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
        aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ∑ k ∈ Finset.range (N - 1),
        if hk : k < N - 1 then
          ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
        else 0 := by
    have hrew : ∑ k : Fin (N + 1 - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k : Fin (N + 1 - 2),
          (if hk : k.val < N - 1 then
            ⟪a ⟨k.val + 1, by omega⟩ - a ⟨k.val, by omega⟩,
              aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left (by have := k.isLt; omega)]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < N - 1 then
        ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ else 0) (N + 1 - 2),
      show N + 1 - 2 = N - 1 by omega]
  have hidx_last : (⟨N + 1 - 2, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
    ext; dsimp; omega
  have hreal_le : TauCeti.moreauEnvelope f τ x - (f y).toReal + ⟪y, xStar⟫_ℝ -
      2 * (τ : ℝ) * ‖xStar‖ ^ 2 - ‖x - z₀‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) ≤
      ⟪x, xStar⟫_ℝ + ⟪x - a ⟨N + 1 - 2, by omega⟩, aStar ⟨N + 1 - 2, by omega⟩⟫_ℝ +
        ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (N + 1 - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ := by
    rw [hidx_last, hsum_fin]
    linarith [htele_env, hnorm_h_sq, hz₀_env, hsum_h, hy_inner]
  refine le_trans ?_
    (le_fitzpatrickOrder (by omega : 2 ≤ N + 1) x xStar (a := a) (aStar := aStar) ha)
  rw [EReal.coe_le_coe_iff]
  exact hreal_le

/-- Exact subdifferential identity (, [BBBRW, Theorem 3.5]): for
$f \in \Gamma_0(X)$ on a real Hilbert space $X$ and every $(x, x^*) \in X \times X$,
$F_{\partial f, \infty}(x, x^*) = f(x) + f^*(x^*)$. -/
theorem fitzpatrickOrderInf_subdifferential_eq_add_fenchelConjugate [CompleteSpace X]
    {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f) (x xStar : X) :
    fitzpatrickOrderInf (TauCeti.subdifferential (innerₗ X) f) x xStar =
      f x + TauCeti.fenchelConjugate (innerₗ X) f xStar := by
  refine le_antisymm (fitzpatrickOrderInf_subdifferential_le_add_fenchelConjugate f x xStar) ?_
  have hφ : TauCeti.IsProper f := isProper_of_inGamma0 hf
  have hlsc := hf.2.1
  have hconv := hf.2.2
  have hfx_bot : f x ≠ ⊥ := hf.1.1 x
  obtain ⟨y₀, hy₀⟩ := hf.1.2
  have hfS_bot : TauCeti.fenchelConjugate (innerₗ X) f xStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hy₀ xStar
  rw [TauCeti.fenchelConjugate_apply]
  have hadd_iSup : f x + (⨆ y : X, (innerₗ X y xStar : EReal) - f y) =
      ⨆ y : X, (f x + ((⟪y, xStar⟫_ℝ : EReal) - f y)) := by
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · rw [hfx_top, EReal.top_add_of_ne_bot]
      · symm
        have hy₀_ne_bot : ((⟪y₀, xStar⟫_ℝ : EReal) - f y₀) ≠ ⊥ := by
          rw [← EReal.coe_toReal hy₀ (hf.1.1 y₀), ← EReal.coe_sub]
          exact EReal.coe_ne_bot _
        refine le_antisymm le_top (le_iSup_of_le y₀ ?_)
        rw [EReal.top_add_of_ne_bot hy₀_ne_bot]
      · simpa only [TauCeti.fenchelConjugate_apply] using hfS_bot
    · rw [← EReal.coe_toReal hfx_top hfx_bot]
      refine le_antisymm ?_ ?_
      · set S : EReal := ⨆ y : X, (innerₗ X y xStar : EReal) - f y
        have hS_ne_bot : S ≠ ⊥ := by
          have hy₀_ne_bot : ((innerₗ X y₀ xStar : EReal) - f y₀) ≠ ⊥ := by
            rw [← EReal.coe_toReal hy₀ (hf.1.1 y₀), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
          exact fun h ↦ hy₀_ne_bot (le_bot_iff.mp (h ▸ le_iSup
            (fun y : X ↦ (innerₗ X y xStar : EReal) - f y) y₀))
        have h_approx : ∀ M : ℝ, (M : EReal) < ((f x).toReal : EReal) + S →
            (M : EReal) ≤ ⨆ y : X, (((f x).toReal : EReal) + ((⟪y, xStar⟫_ℝ : EReal) - f y)) := by
          intro M hM
          have hltS : ((M - (f x).toReal : ℝ) : EReal) < S := by
            generalize hS_eq : S = s₀ at hS_ne_bot hM ⊢
            induction s₀ with
            | bot => exact absurd rfl hS_ne_bot
            | top => exact EReal.coe_lt_top _
            | coe s =>
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hM
              rw [EReal.coe_lt_coe_iff]; linarith
          obtain ⟨y, hy_gt⟩ := lt_iSup_iff.mp hltS
          refine le_trans ?_
            (le_iSup (fun y : X ↦ (((f x).toReal : EReal) + ((⟪y, xStar⟫_ℝ : EReal) - f y))) y)
          have hadd := add_le_add_left hy_gt.le (((f x).toReal : EReal))
          rw [← EReal.coe_add, sub_add_cancel, add_comm] at hadd
          simpa only [innerₗ_apply_apply] using hadd
        generalize hRHS :
          (⨆ y : X, (((f x).toReal : EReal) + ((⟪y, xStar⟫_ℝ : EReal) - f y))) = R
        induction R with
        | top => exact le_top
        | bot =>
          exfalso
          have hy₀_le : ((f x).toReal : EReal) + ((⟪y₀, xStar⟫_ℝ : EReal) - f y₀) ≤ ⊥ :=
            hRHS ▸
              le_iSup (fun y : X ↦ (((f x).toReal : EReal) + ((⟪y, xStar⟫_ℝ : EReal) - f y))) y₀
          rw [← EReal.coe_toReal hy₀ (hf.1.1 y₀), ← EReal.coe_sub, ← EReal.coe_add] at hy₀_le
          exact not_le_of_gt (EReal.bot_lt_coe _) hy₀_le
        | coe r =>
          by_contra hnot_le; push Not at hnot_le
          obtain ⟨M, hM_gt, hM_lt⟩ := EReal.exists_between_coe_real hnot_le
          exact not_lt_of_ge (hRHS ▸ h_approx M hM_lt) hM_gt
      · refine iSup_le fun y ↦ add_le_add_right ?_ _
        exact le_iSup (fun y ↦ (innerₗ X y xStar : EReal) - f y) y
  rw [hadd_iSup]
  refine iSup_le fun y ↦ ?_
  rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_top
  · simp [hfy_top]
  rw [← EReal.coe_toReal hfy_top (hf.1.1 y), ← EReal.coe_sub]
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hnot
  have hlt_fx : ((r - (⟪y, xStar⟫_ℝ - (f y).toReal) : ℝ) : EReal) < f x := by
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · rw [hfx_top]; exact EReal.coe_lt_top _
    · rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr_lt
      rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨τ₀, hτ₀_pos, hτ₀_gt⟩ := exists_tau_lt_moreauEnvelope hf hlt_fx
  let M₀ := r - (⟪y, xStar⟫_ℝ - (f y).toReal)
  let δ := (TauCeti.moreauEnvelope f τ₀ x - M₀) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ, M₀]; linarith
  let τ_real := min (τ₀ : ℝ) (δ / (2 * (‖xStar‖ ^ 2 + 1)))
  have hτ_pos : 0 < τ_real := by dsimp only [τ_real]; positivity
  let τ : ℝ≥0 := ⟨τ_real, le_of_lt hτ_pos⟩
  have hτ_nn : (0 : ℝ≥0) < τ := NNReal.coe_pos.1 hτ_pos
  have hτ_le_τ₀ : τ ≤ τ₀ := NNReal.coe_le_coe.1 (min_le_left _ _)
  have hτ_env : TauCeti.moreauEnvelope f τ₀ x ≤ TauCeti.moreauEnvelope f τ x :=
    moreauEnvelope_antitone_param hf hτ_nn hτ_le_τ₀ x
  have h2τ_xS : 2 * (τ : ℝ) * ‖xStar‖ ^ 2 ≤ δ := by
    have hle : (τ : ℝ) ≤ δ / (2 * (‖xStar‖ ^ 2 + 1)) := min_le_right _ _
    have h1 : 2 * (τ : ℝ) * ‖xStar‖ ^ 2 ≤
        2 * (δ / (2 * (‖xStar‖ ^ 2 + 1))) * (‖xStar‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg ‖xStar‖, show (0 : ℝ) < τ from hτ_pos]
    have h2 : 2 * (δ / (2 * (‖xStar‖ ^ 2 + 1))) * (‖xStar‖ ^ 2 + 1) = δ := by field_simp
    linarith
  let C_N := ‖x - (y - (τ : ℝ) • xStar)‖ ^ 2 / (2 * (τ : ℝ) * δ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt C_N
  let N := N₀ + 1
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have hN_err : ‖x - (y - (τ : ℝ) • xStar)‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (τ : ℝ) * (N : ℝ))]
    have h1 : C_N ≤ (N : ℝ) :=
      le_of_lt (lt_of_lt_of_le hN₀ (by dsimp only [N]; push_cast; linarith))
    rw [div_le_iff₀ (by positivity : 0 < 2 * (τ : ℝ) * δ)] at h1
    nlinarith [show (0 : ℝ) < τ from hτ_pos]
  have hr_le : r ≤ TauCeti.moreauEnvelope f τ x - (f y).toReal + ⟪y, xStar⟫_ℝ -
      2 * (τ : ℝ) * ‖xStar‖ ^ 2 -
      ‖x - (y - (τ : ℝ) • xStar)‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) := by
    dsimp only [δ, M₀] at hτ_env h2τ_xS hN_err ⊢
    linarith
  have hr_le_inf : ((r : ℝ) : EReal) ≤
      fitzpatrickOrderInf (TauCeti.subdifferential (innerₗ X) f) x xStar := by
    calc ((r : ℝ) : EReal)
        ≤ ((TauCeti.moreauEnvelope f τ x - (f y).toReal + ⟪y, xStar⟫_ℝ -
              2 * (τ : ℝ) * ‖xStar‖ ^ 2 -
              ‖x - (y - (τ : ℝ) • xStar)‖ ^ 2 / (2 * (τ : ℝ) * (N : ℝ)) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hr_le
      _ ≤ fitzpatrickOrder (N + 1) (TauCeti.subdifferential (innerₗ X) f) x xStar :=
          polygonal_riemann_fitzpatrick_bound hf x xStar y hfy_top hτ_nn hN_pos
      _ ≤ fitzpatrickOrderInf (TauCeti.subdifferential (innerₗ X) f) x xStar :=
          fitzpatrickOrder_le_fitzpatrickOrderInf (by omega : 2 ≤ N + 1) _ x xStar
  exact not_lt_of_ge hr_le_inf hr_gt

end FitzpatrickOrder

end Papers.arxiv_2206_14872
