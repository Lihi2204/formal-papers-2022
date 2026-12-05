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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2206_14872.CyclicMonotonicity
public import Papers.arxiv_2206_14872.Examples

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Higher-Order Carlier Bounds, Series Lower Bounds, and Examples

Formalization under standard Lean axioms of the second half of Section 7 (*Cyclic monotonicity*,
, lines 1610–1861) of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*On Carlier's inequality* (`arXiv:2206.14872v1`). On a real Hilbert space $X$, we prove the cyclic
telescoping inner-product identity (Lemma 7.2, ), the finite higher-order
Minty resolvent lower bounds on $F_{A, n}(x, x^*) - \langle x, x^* \rangle$ (Theorem 7.3,
 and ), the infinite-series lower bound on the Fenchel–Young
gap $G_f(x, x^*)$ via iterated proximal steps (Corollary 7.4, ), the
summability and $o(\sqrt{\gamma_k})$ decay remark on $\mathrm{dom}\, f \times \mathrm{dom}\, f^*$
(Remark 7.5), and the closed-form series sharpenings for subspace indicators $\iota_U$
(Example 7.6) and the quadratic energy $\frac{1}{2}\|\cdot\|^2$ (Example 7.7).

## Main declarations

- **Cyclic telescoping and higher-order resolvent bounds (Lemma 7.2 & Theorem 7.3)**:
  `cyclic_telescoping_inner_sum_nat`, `cyclic_telescoping_inner_sum`,
  `fitzpatrickOrder_sub_inner_ge_sum_of_mem_graph`, `iteratedMintyDual`,
  `iteratedMintyDual_zero`, `iteratedMintyDual_succ`, `iteratedMintyPrimal`,
  `iteratedMintyPrimal_def`, `iteratedMintyPrimal_mem_graph`,
  `inner_iteratedMintyPrimal_sub_iteratedMintyDual`, `fitzpatrickOrder_sub_inner_ge_sum_resolvent`,
  `fitzpatrickOrder_sub_inner_ge_first_add_sum_resolvent`.
- **Infinite-series lower bound and decay (Corollary 7.4 & Remark 7.5)**:
  `iteratedProxDual`, `iteratedProxDual_zero`, `iteratedProxDual_succ`, `iteratedProxPrimal`,
  `iteratedProxPrimal_def`, `iteratedProxDual_eq_iteratedMintyDual`,
  `iteratedProxPrimal_eq_iteratedMintyPrimal`, `sum_range_proximalOp_sq_div_le_fenchelYoungGap`,
  `tsum_ennreal_proximalOp_sq_div_le_fenchelYoungGap`,
  `summable_and_tendsto_proximalOp_div_sqrt_of_mem_dom`, `carlierBound_le_tsum_ennreal_proximalOp`.
- **Examples (Examples 7.6 & 7.7)**:
  `inGamma0_indicatorEReal_subspace`, `proximalOp_indicatorEReal_subspace`,
  `iteratedProxDual_indicatorEReal_subspace`, `iteratedProxDual_indicatorEReal_subspace_mem`,
  `iteratedProxPrimal_indicatorEReal_subspace_zero`,
  `iteratedProxPrimal_indicatorEReal_subspace_succ`, `seriesTerm_indicatorEReal_subspace_zero`,
  `seriesTerm_indicatorEReal_subspace_succ`, `tsum_ennreal_indicatorEReal_subspace`,
  `carlierBound_lt_tsum_ennreal_indicatorEReal_subspace`, `iteratedProxDual_halfNormSq`,
  `iteratedProxPrimal_halfNormSq`, `seriesTerm_halfNormSq`, `summable_and_tsum_halfNormSq`,
  `carlierBound_lt_tsum_halfNormSq`.

## Source correspondence

- `main.tex`, Section 7:
  - Lemma 7.2 (, lines 1612–1659): `cyclic_telescoping_inner_sum_nat`,
    `cyclic_telescoping_inner_sum`.
  - Theorem 7.3 (, , lines 1662–1711):
    `fitzpatrickOrder_sub_inner_ge_sum_of_mem_graph`, `iteratedMintyDual`, `iteratedMintyPrimal`,
    `fitzpatrickOrder_sub_inner_ge_sum_resolvent`,
    `fitzpatrickOrder_sub_inner_ge_first_add_sum_resolvent`.
  - Corollary 7.4 (, , , lines 1713–1747):
    `iteratedProxDual`, `iteratedProxPrimal`, `sum_range_proximalOp_sq_div_le_fenchelYoungGap`,
    `tsum_ennreal_proximalOp_sq_div_le_fenchelYoungGap`.
  - Remark 7.5 (lines 1749–1766): `summable_and_tendsto_proximalOp_div_sqrt_of_mem_dom`,
    `carlierBound_le_tsum_ennreal_proximalOp`.
  - Example 7.6 (lines 1768–1810): `iteratedProxDual_indicatorEReal_subspace`,
    `iteratedProxPrimal_indicatorEReal_subspace_zero`,
    `iteratedProxPrimal_indicatorEReal_subspace_succ`, `tsum_ennreal_indicatorEReal_subspace`,
    `carlierBound_lt_tsum_ennreal_indicatorEReal_subspace`.
  - Example 7.7 (lines 1813–1861): `iteratedProxDual_halfNormSq`, `iteratedProxPrimal_halfNormSq`,
    `seriesTerm_halfNormSq`, `summable_and_tsum_halfNormSq`, `carlierBound_lt_tsum_halfNormSq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_14872

/-! ### Lemma 7.2 and Theorem 7.3: Cyclic Telescoping and Higher-Order Resolvent Bounds -/

section HigherOrderResolvent

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Indexed inductive form of the cyclic telescoping inner-product identity:
for every $m \in \mathbb{N}$, $x, x^* \in X$, and sequences $(a_k), (a_k^*) : \mathbb{N} \to X$,
$\langle x - a_m, a_m^* \rangle + \langle a_0 - x, x^* \rangle +
\sum_{k=0}^{m-1} \langle a_{k+1} - a_k, a_k^* \rangle =
\langle a_0 - x, x^* - a_0^* \rangle +
\sum_{k=0}^{m-1} \langle a_{k+1} - x, a_k^* - a_{k+1}^* \rangle$. -/
theorem cyclic_telescoping_inner_sum_nat (m : ℕ) (x xStar : X) (a aStar : ℕ → X) :
    ⟪x - a m, aStar m⟫_ℝ + ⟪a 0 - x, xStar⟫_ℝ +
        ∑ k ∈ Finset.range m, ⟪a (k + 1) - a k, aStar k⟫_ℝ =
      ⟪a 0 - x, xStar - aStar 0⟫_ℝ +
        ∑ k ∈ Finset.range m, ⟪a (k + 1) - x, aStar k - aStar (k + 1)⟫_ℝ := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [show x - a 0 = -(a 0 - x) by abel, inner_neg_left, inner_sub_right]
    ring
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : ⟪x - a (j + 1), aStar (j + 1)⟫_ℝ + ⟪a (j + 1) - a j, aStar j⟫_ℝ =
        ⟪x - a j, aStar j⟫_ℝ + ⟪a (j + 1) - x, aStar j - aStar (j + 1)⟫_ℝ := by
      rw [inner_sub_left x (a (j + 1)), inner_sub_left (a (j + 1)) (a j),
        inner_sub_left x (a j), inner_sub_left (a (j + 1)) x,
        inner_sub_right (a (j + 1)) (aStar j) (aStar (j + 1)),
        inner_sub_right x (aStar j) (aStar (j + 1))]
      ring
    calc ⟪x - a (j + 1), aStar (j + 1)⟫_ℝ + ⟪a 0 - x, xStar⟫_ℝ +
          ((∑ k ∈ Finset.range j, ⟪a (k + 1) - a k, aStar k⟫_ℝ) +
            ⟪a (j + 1) - a j, aStar j⟫_ℝ)
        = (⟪x - a (j + 1), aStar (j + 1)⟫_ℝ + ⟪a (j + 1) - a j, aStar j⟫_ℝ) +
            ⟪a 0 - x, xStar⟫_ℝ + ∑ k ∈ Finset.range j, ⟪a (k + 1) - a k, aStar k⟫_ℝ := by ring
      _ = (⟪x - a j, aStar j⟫_ℝ + ⟪a (j + 1) - x, aStar j - aStar (j + 1)⟫_ℝ) +
            ⟪a 0 - x, xStar⟫_ℝ + ∑ k ∈ Finset.range j, ⟪a (k + 1) - a k, aStar k⟫_ℝ := by
          rw [hstep]
      _ = (⟪x - a j, aStar j⟫_ℝ + ⟪a 0 - x, xStar⟫_ℝ +
            ∑ k ∈ Finset.range j, ⟪a (k + 1) - a k, aStar k⟫_ℝ) +
            ⟪a (j + 1) - x, aStar j - aStar (j + 1)⟫_ℝ := by ring
      _ = (⟪a 0 - x, xStar - aStar 0⟫_ℝ +
            ∑ k ∈ Finset.range j, ⟪a (k + 1) - x, aStar k - aStar (k + 1)⟫_ℝ) +
            ⟪a (j + 1) - x, aStar j - aStar (j + 1)⟫_ℝ := by rw [ih]
      _ = ⟪a 0 - x, xStar - aStar 0⟫_ℝ +
            ((∑ k ∈ Finset.range j, ⟪a (k + 1) - x, aStar k - aStar (k + 1)⟫_ℝ) +
              ⟪a (j + 1) - x, aStar j - aStar (j + 1)⟫_ℝ) := by ring

private noncomputable def cyclicInnerDiffSum {n : ℕ} (hn : 2 ≤ n) (x xStar : X)
    (a aStar : Fin (n - 1) → X) : ℝ :=
  ⟪a ⟨0, by omega⟩ - x, xStar - aStar ⟨0, by omega⟩⟫_ℝ +
    ∑ k : Fin (n - 2),
      ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
        aStar ⟨k.val, by have := k.isLt; omega⟩ -
          aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ

/-- Cyclic telescoping inner-product identity (Lemma 7.2, ): for $n \ge 2$,
$(x, x^*) \in X \times X$, and $(a_1, a_1^*), \dots, (a_{n-1}, a_{n-1}^*) \in X \times X$,
$\langle x - a_{n-1}, a_{n-1}^* \rangle + \langle a_1 - x, x^* \rangle +
\sum_{k=1}^{n-2} \langle a_{k+1} - a_k, a_k^* \rangle =
\langle a_1 - x, x^* - a_1^* \rangle + \sum_{k=2}^{n-1} \langle a_k - x, a_{k-1}^* - a_k^* \rangle$.
-/
theorem cyclic_telescoping_inner_sum {n : ℕ} (hn : 2 ≤ n) (x xStar : X)
    (a aStar : Fin (n - 1) → X) :
    ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ + ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
            aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ⟪a ⟨0, by omega⟩ - x, xStar - aStar ⟨0, by omega⟩⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
            aStar ⟨k.val, by have := k.isLt; omega⟩ -
              aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ := by
  change _ = cyclicInnerDiffSum hn x xStar a aStar
  let aNat : ℕ → X := fun k ↦ if hk : k < n - 1 then a ⟨k, hk⟩ else 0
  let aStarNat : ℕ → X := fun k ↦ if hk : k < n - 1 then aStar ⟨k, hk⟩ else 0
  have hid := cyclic_telescoping_inner_sum_nat (n - 2) x xStar aNat aStarNat
  have ha0 : aNat 0 = a ⟨0, by omega⟩ := dite_eq_left (by omega)
  have haS0 : aStarNat 0 = aStar ⟨0, by omega⟩ := dite_eq_left (by omega)
  have ham : aNat (n - 2) = a ⟨n - 2, by omega⟩ := dite_eq_left (by omega)
  have haSm : aStarNat (n - 2) = aStar ⟨n - 2, by omega⟩ := dite_eq_left (by omega)
  have hsum1 : ∑ k : Fin (n - 2),
      ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
        aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
      ∑ k ∈ Finset.range (n - 2), ⟪aNat (k + 1) - aNat k, aStarNat k⟫_ℝ := by
    have hrew : ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k : Fin (n - 2),
          (if hk : k.val < n - 2 then
            ⟪a ⟨k.val + 1, by omega⟩ - a ⟨k.val, by omega⟩, aStar ⟨k.val, by omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < n - 2 then
        ⟪a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩, aStar ⟨k, by omega⟩⟫_ℝ
      else 0)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [dite_eq_left hk]
    simp [aNat, aStarNat, show k + 1 < n - 1 by omega, show k < n - 1 by omega]
  have hsum2 : cyclicInnerDiffSum hn x xStar a aStar =
      ⟪aNat 0 - x, aStarNat 0 - aStarNat 0⟫_ℝ - ⟪aNat 0 - x, aStarNat 0 - aStarNat 0⟫_ℝ +
        (⟪a ⟨0, by omega⟩ - x, xStar - aStar ⟨0, by omega⟩⟫_ℝ +
          ∑ k ∈ Finset.range (n - 2), ⟪aNat (k + 1) - x, aStarNat k - aStarNat (k + 1)⟫_ℝ) := by
    dsimp only [cyclicInnerDiffSum]
    have hrew : ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
          aStar ⟨k.val, by have := k.isLt; omega⟩ -
            aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k : Fin (n - 2),
          (if hk : k.val < n - 2 then
            ⟪a ⟨k.val + 1, by omega⟩ - x, aStar ⟨k.val, by omega⟩ - aStar ⟨k.val + 1, by omega⟩⟫_ℝ
          else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
    have htail : ∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
          aStar ⟨k.val, by have := k.isLt; omega⟩ -
            aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ =
        ∑ k ∈ Finset.range (n - 2), ⟪aNat (k + 1) - x, aStarNat k - aStarNat (k + 1)⟫_ℝ := by
      rw [hrew, Fin.sum_univ_eq_sum_range (fun k ↦
        if hk : k < n - 2 then
          ⟪a ⟨k + 1, by omega⟩ - x, aStar ⟨k, by omega⟩ - aStar ⟨k + 1, by omega⟩⟫_ℝ
        else 0)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left hk]
      simp [aNat, aStarNat, show k + 1 < n - 1 by omega, show k < n - 1 by omega]
    rw [htail]; ring
  rw [hsum1, hsum2, ← ha0, ← haS0, ← ham, ← haSm]
  linarith [hid]

/-- First inequality of Theorem 7.3: if $(a_1, a_1^*), \dots,
(a_{n-1}, a_{n-1}^*) \in \mathrm{gra}\, A$ ($n \ge 2$), then
$\langle a_1 - x, x^* - a_1^* \rangle + \sum_{k=2}^{n-1} \langle a_k - x, a_{k-1}^* - a_k^* \rangle
\le F_{A, n}(x, x^*) - \langle x, x^* \rangle$. -/
theorem fitzpatrickOrder_sub_inner_ge_sum_of_mem_graph {n : ℕ} (hn : 2 ≤ n) {A : X → Set X}
    (x xStar : X) {a aStar : Fin (n - 1) → X} (ha : ∀ k, aStar k ∈ A (a k)) :
    ((⟪a ⟨0, by omega⟩ - x, xStar - aStar ⟨0, by omega⟩⟫_ℝ +
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
            aStar ⟨k.val, by have := k.isLt; omega⟩ -
              aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ : ℝ) : EReal) ≤
      fitzpatrickOrder n A x xStar - (⟪x, xStar⟫_ℝ : EReal) := by
  change (cyclicInnerDiffSum hn x xStar a aStar : EReal) ≤ _
  have hle := EReal.sub_le_sub (le_fitzpatrickOrder hn x xStar ha)
    (le_rfl : (⟪x, xStar⟫_ℝ : EReal) ≤ (⟪x, xStar⟫_ℝ : EReal))
  rw [← EReal.coe_sub] at hle
  have hid : ⟪x, xStar⟫_ℝ + ⟪x - a ⟨n - 2, by omega⟩, aStar ⟨n - 2, by omega⟩⟫_ℝ +
      ⟪a ⟨0, by omega⟩ - x, xStar⟫_ℝ +
      (∑ k : Fin (n - 2),
        ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - a ⟨k.val, by have := k.isLt; omega⟩,
          aStar ⟨k.val, by have := k.isLt; omega⟩⟫_ℝ) - ⟪x, xStar⟫_ℝ =
      cyclicInnerDiffSum hn x xStar a aStar := by
    dsimp only [cyclicInnerDiffSum]
    rw [← cyclic_telescoping_inner_sum hn x xStar a aStar]
    ring
  rwa [hid] at hle

/-- Iterated Minty dual sequence $(a_k^*)_{k \ge 0}$ for an operator $A$, step-size sequence
$(\gamma_k)_{k \ge 0}$, and base pair $(x, x^*)$: $a_0^* = x^*$ and
$a_{k+1}^* = \gamma_k^{-1}(x + \gamma_k a_k^* - J_{\gamma_k A}(x + \gamma_k a_k^*))$. -/
noncomputable def iteratedMintyDual (A : X → Set X) (γ : ℕ → ℝ) (x xStar : X) : ℕ → X
  | 0 => xStar
  | k + 1 => mintyDual A (γ k) x (iteratedMintyDual A γ x xStar k)

/-- Initial value of `iteratedMintyDual`: $a_0^* = x^*$. -/
@[simp, grind =]
theorem iteratedMintyDual_zero (A : X → Set X) (γ : ℕ → ℝ) (x xStar : X) :
    iteratedMintyDual A γ x xStar 0 = xStar :=
  rfl

/-- Recursive step of `iteratedMintyDual`:
$a_{k+1}^* = \mathrm{mintyDual}\, A\, \gamma_k\, x\, a_k^*$. -/
@[simp, grind =]
theorem iteratedMintyDual_succ (A : X → Set X) (γ : ℕ → ℝ) (x xStar : X) (k : ℕ) :
    iteratedMintyDual A γ x xStar (k + 1) =
      mintyDual A (γ k) x (iteratedMintyDual A γ x xStar k) :=
  rfl

/-- Iterated Minty primal sequence $(a_{k+1})_{k \ge 0}$ for an operator $A$, step-size sequence
$(\gamma_k)_{k \ge 0}$, and base pair $(x, x^*)$:
$a_{k+1} = J_{\gamma_k A}(x + \gamma_k a_k^*)$. -/
noncomputable def iteratedMintyPrimal (A : X → Set X) (γ : ℕ → ℝ) (x xStar : X) (k : ℕ) : X :=
  mintyPrimal A (γ k) x (iteratedMintyDual A γ x xStar k)

/-- Definitional unfolding of `iteratedMintyPrimal`. -/
theorem iteratedMintyPrimal_def (A : X → Set X) (γ : ℕ → ℝ) (x xStar : X) (k : ℕ) :
    iteratedMintyPrimal A γ x xStar k =
      MonotoneOperator.resolvent A (γ k) (x + γ k • iteratedMintyDual A γ x xStar k) :=
  rfl

/-- Every iterated Minty pair $(a_{k+1}, a_{k+1}^*)$ belongs to $\mathrm{gra}\, A$ when $A$ is
maximally monotone on a real Hilbert space and $\gamma_k > 0$. -/
theorem iteratedMintyPrimal_mem_graph [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) (k : ℕ) :
    iteratedMintyDual A γ x xStar (k + 1) ∈ A (iteratedMintyPrimal A γ x xStar k) :=
  mintyDual_mem hA (hγ k) x (iteratedMintyDual A γ x xStar k)

/-- Stepwise Minty inner-product identity for `iteratedMintyPrimal` and `iteratedMintyDual`:
$\langle a_{k+1} - x, a_k^* - a_{k+1}^* \rangle =
\gamma_k^{-1} \|x - J_{\gamma_k A}(x + \gamma_k a_k^*)\|^2$. -/
theorem inner_iteratedMintyPrimal_sub_iteratedMintyDual (A : X → Set X) {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (x xStar : X) (k : ℕ) :
    ⟪iteratedMintyPrimal A γ x xStar k - x,
        iteratedMintyDual A γ x xStar k - iteratedMintyDual A γ x xStar (k + 1)⟫_ℝ =
      ‖x - MonotoneOperator.resolvent A (γ k) (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 /
        γ k :=
  inner_mintyPrimal_sub_mintyDual A (hγ k) x (iteratedMintyDual A γ x xStar k)

/-- Higher-order Minty resolvent lower bound (Theorem 7.3, ): for maximally
monotone $A$ on a real Hilbert space, positive step sizes $(\gamma_k)_{k \ge 0}$, and $n \ge 2$,
$\sum_{k=0}^{n-2} \gamma_k^{-1} \|x - J_{\gamma_k A}(x + \gamma_k a_k^*)\|^2 \le
F_{A, n}(x, x^*) - \langle x, x^* \rangle$. -/
theorem fitzpatrickOrder_sub_inner_ge_sum_resolvent [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {n : ℕ} (hn : 2 ≤ n) :
    ((∑ k ∈ Finset.range (n - 1),
        ‖x - MonotoneOperator.resolvent A (γ k) (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 /
          γ k : ℝ) : EReal) ≤
      fitzpatrickOrder n A x xStar - (⟪x, xStar⟫_ℝ : EReal) := by
  let a : Fin (n - 1) → X := fun k ↦ iteratedMintyPrimal A γ x xStar k.val
  let aStar : Fin (n - 1) → X := fun k ↦ iteratedMintyDual A γ x xStar (k.val + 1)
  have ha : ∀ k : Fin (n - 1), aStar k ∈ A (a k) := fun k ↦
    iteratedMintyPrimal_mem_graph hA hγ x xStar k.val
  have hbound := fitzpatrickOrder_sub_inner_ge_sum_of_mem_graph hn x xStar ha
  have hsum_eq : ∑ k ∈ Finset.range (n - 1),
      ‖x - MonotoneOperator.resolvent A (γ k) (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 /
        γ k = cyclicInnerDiffSum hn x xStar a aStar := by
    dsimp only [cyclicInnerDiffSum]
    have hsplit : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => enter [1]; rw [hsplit]
    rw [Finset.sum_range_succ']
    have h0 : ‖x - MonotoneOperator.resolvent A (γ 0)
        (x + γ 0 • iteratedMintyDual A γ x xStar 0)‖ ^ 2 / γ 0 =
        ⟪a ⟨0, by omega⟩ - x, xStar - aStar ⟨0, by omega⟩⟫_ℝ := by
      simpa only [a, aStar, iteratedMintyDual_zero] using
        (inner_iteratedMintyPrimal_sub_iteratedMintyDual A hγ x xStar 0).symm
    have htail : ∑ k ∈ Finset.range (n - 2),
        ‖x - MonotoneOperator.resolvent A (γ (k + 1))
          (x + γ (k + 1) • iteratedMintyDual A γ x xStar (k + 1))‖ ^ 2 / γ (k + 1) =
        ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
            aStar ⟨k.val, by have := k.isLt; omega⟩ -
              aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ := by
      have hrew : ∑ k : Fin (n - 2),
          ⟪a ⟨k.val + 1, by have := k.isLt; omega⟩ - x,
            aStar ⟨k.val, by have := k.isLt; omega⟩ -
              aStar ⟨k.val + 1, by have := k.isLt; omega⟩⟫_ℝ =
          ∑ k : Fin (n - 2),
            (if hk : k.val < n - 2 then
              ⟪a ⟨k.val + 1, by omega⟩ - x,
                aStar ⟨k.val, by omega⟩ - aStar ⟨k.val + 1, by omega⟩⟫_ℝ
            else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun k ↦
        if hk : k < n - 2 then
          ⟪a ⟨k + 1, by omega⟩ - x, aStar ⟨k, by omega⟩ - aStar ⟨k + 1, by omega⟩⟫_ℝ
        else 0)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left hk]
      simpa only [a, aStar] using
        (inner_iteratedMintyPrimal_sub_iteratedMintyDual A hγ x xStar (k + 1)).symm
    rw [h0, htail, add_comm]
  rwa [hsum_eq]

/-- Split first-term plus tail form of Theorem 7.3:
$\gamma_0^{-1}\|x - J_{\gamma_0 A}(x + \gamma_0 x^*)\|^2 +
\sum_{k=1}^{n-2} \gamma_k^{-1}\|x - J_{\gamma_k A}(x + \gamma_k a_k^*)\|^2 \le
F_{A, n}(x, x^*) - \langle x, x^* \rangle$ for $n \ge 2$. -/
theorem fitzpatrickOrder_sub_inner_ge_first_add_sum_resolvent [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {n : ℕ} (hn : 2 ≤ n) :
    ((‖x - MonotoneOperator.resolvent A (γ 0) (x + γ 0 • xStar)‖ ^ 2 / γ 0 +
        ∑ k ∈ Finset.Ico 1 (n - 1),
          ‖x - MonotoneOperator.resolvent A (γ k)
            (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 / γ k : ℝ) : EReal) ≤
      fitzpatrickOrder n A x xStar - (⟪x, xStar⟫_ℝ : EReal) := by
  have hbound := fitzpatrickOrder_sub_inner_ge_sum_resolvent hA hγ x xStar hn
  have hsplit : ∑ k ∈ Finset.range (n - 1),
      ‖x - MonotoneOperator.resolvent A (γ k) (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 /
        γ k =
      ‖x - MonotoneOperator.resolvent A (γ 0) (x + γ 0 • xStar)‖ ^ 2 / γ 0 +
        ∑ k ∈ Finset.Ico 1 (n - 1),
          ‖x - MonotoneOperator.resolvent A (γ k)
            (x + γ k • iteratedMintyDual A γ x xStar k)‖ ^ 2 / γ k := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => enter [1]; rw [h1]
    rw [Finset.sum_range_succ', iteratedMintyDual_zero, add_comm]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, show n - 1 - 1 = n - 2 by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  rwa [hsplit] at hbound

end HigherOrderResolvent

/-! ### Corollary 7.4 and Remark 7.5: Series Lower Bound on $G_f(x, x^*)$ and Decay -/

section SeriesLowerBound

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Iterated proximal dual sequence $(a_k^*)_{k \ge 0}$ for $f : X \to \overline{\mathbb{R}}$,
step sizes $(\gamma_k)_{k \ge 0}$, and $(x, x^*) \in X \times X$:
$a_0^* = x^*$ and
$a_{k+1}^* = \gamma_k^{-1}(x + \gamma_k a_k^* - \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*))$.
-/
noncomputable def iteratedProxDual (f : X → EReal) (γ : ℕ → ℝ) (x xStar : X) : ℕ → X
  | 0 => xStar
  | k + 1 =>
    (γ k)⁻¹ •
      (x + γ k • iteratedProxDual f γ x xStar k -
        VariationalAnalysis.proximalOp f (Real.toNNReal (γ k))
          (x + γ k • iteratedProxDual f γ x xStar k))

/-- Initial value of `iteratedProxDual`: $a_0^* = x^*$. -/
@[simp, grind =]
theorem iteratedProxDual_zero (f : X → EReal) (γ : ℕ → ℝ) (x xStar : X) :
    iteratedProxDual f γ x xStar 0 = xStar :=
  rfl

/-- Recursive step of `iteratedProxDual` for $\gamma_k \ge 0$. -/
theorem iteratedProxDual_succ (f : X → EReal) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (x xStar : X) (k : ℕ) :
    iteratedProxDual f γ x xStar (k + 1) =
      (γ k)⁻¹ •
        (x + γ k • iteratedProxDual f γ x xStar k -
          VariationalAnalysis.proximalOp f ⟨γ k, hγ k⟩
            (x + γ k • iteratedProxDual f γ x xStar k)) := by
  simp only [iteratedProxDual, Real.toNNReal_of_nonneg (hγ k)]
  rfl

/-- Iterated proximal primal sequence $(a_{k+1})_{k \ge 0}$:
$a_{k+1} = \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*)$. -/
noncomputable def iteratedProxPrimal (f : X → EReal) (γ : ℕ → ℝ) (x xStar : X) (k : ℕ) : X :=
  VariationalAnalysis.proximalOp f (Real.toNNReal (γ k))
    (x + γ k • iteratedProxDual f γ x xStar k)

/-- Evaluation of `iteratedProxPrimal` when $0 \le \gamma_k$. -/
theorem iteratedProxPrimal_def (f : X → EReal) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (x xStar : X) (k : ℕ) :
    iteratedProxPrimal f γ x xStar k =
      VariationalAnalysis.proximalOp f ⟨γ k, hγ k⟩ (x + γ k • iteratedProxDual f γ x xStar k) := by
  simp only [iteratedProxPrimal, Real.toNNReal_of_nonneg (hγ k)]
  rfl

/-- Identification of `iteratedProxDual` with `iteratedMintyDual (∂f)` for $f \in \Gamma_0(X)$ and
$\gamma_k > 0$. -/
theorem iteratedProxDual_eq_iteratedMintyDual [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) (k : ℕ) :
    iteratedProxDual f γ x xStar k =
      iteratedMintyDual (TauCeti.subdifferential (innerₗ X) f) γ x xStar k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [iteratedProxDual_succ f (fun m ↦ (hγ m).le), ih, iteratedMintyDual_succ, mintyDual_def,
      MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
        hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (hγ j)]

/-- Identification of `iteratedProxPrimal` with `iteratedMintyPrimal (∂f)` for $f \in \Gamma_0(X)$
and $\gamma_k > 0$. -/
theorem iteratedProxPrimal_eq_iteratedMintyPrimal [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) (k : ℕ) :
    iteratedProxPrimal f γ x xStar k =
      iteratedMintyPrimal (TauCeti.subdifferential (innerₗ X) f) γ x xStar k := by
  have hnn : Real.toNNReal (γ k) = (⟨γ k, (hγ k).le⟩ : ℝ≥0) := Real.toNNReal_of_nonneg (hγ k).le
  simp only [iteratedProxPrimal, iteratedMintyPrimal, mintyPrimal_def, hnn,
    iteratedProxDual_eq_iteratedMintyDual hf hγ]
  exact (MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (hγ k) _).symm

/-- Finite partial-sum lower bound on $G_f(x, x^*)$ for $f \in \Gamma_0(X)$ and positive step
sizes $(\gamma_k)_{k \ge 0}$. -/
theorem sum_range_proximalOp_sq_div_le_fenchelYoungGap [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) (N : ℕ) :
    ((∑ k ∈ Finset.range N,
        ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k : ℝ) : EReal) ≤
      fenchelYoungGap f x xStar := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · simp only [Finset.range_zero, Finset.sum_empty, EReal.coe_zero]
    exact fenchelYoungGap_nonneg hf x xStar
  have hmax : MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ X) f) :=
    MonotoneOperator.isMaximalMonotone_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous
  have hn2 : 2 ≤ N + 1 := by omega
  have hbound := fitzpatrickOrder_sub_inner_ge_sum_resolvent hmax hγ x xStar (n := N + 1) hn2
  have hterm_eq : ∀ k : ℕ,
      ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
        (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k =
      ‖x - MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ X) f) (γ k)
        (x + γ k • iteratedMintyDual (TauCeti.subdifferential (innerₗ X) f) γ x xStar k)‖ ^ 2 /
        γ k := fun k ↦ by
    rw [iteratedProxDual_eq_iteratedMintyDual hf hγ,
      MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
        hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (hγ k)]
  simp only [Nat.add_sub_cancel] at hbound
  simp_rw [hterm_eq]
  calc ((∑ k ∈ Finset.range N,
          ‖x - MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ X) f) (γ k)
            (x + γ k •
              iteratedMintyDual (TauCeti.subdifferential (innerₗ X) f) γ x xStar k)‖ ^ 2 /
            γ k : ℝ) : EReal)
      ≤ fitzpatrickOrder (N + 1) (TauCeti.subdifferential (innerₗ X) f) x xStar -
          (⟪x, xStar⟫_ℝ : EReal) := hbound
    _ ≤ fitzpatrickOrderInf (TauCeti.subdifferential (innerₗ X) f) x xStar -
          (⟪x, xStar⟫_ℝ : EReal) :=
        EReal.sub_le_sub (fitzpatrickOrder_le_fitzpatrickOrderInf hn2 _ x xStar) le_rfl
    _ = fenchelYoungGap f x xStar := by
        rw [fitzpatrickOrderInf_subdifferential_eq_add_fenchelConjugate hf x xStar,
          fenchelYoungGap_def]

/-- Infinite-series Carlier lower bound (Corollary 7.4, , ):
for $f \in \Gamma_0(X)$ on a real Hilbert space $X$, any $x, x^* \in X$, and any positive step-size
sequence $(\gamma_k)_{k \ge 0}$,
$\sum_{k=0}^\infty \gamma_k^{-1}\|x - \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*)\|^2 \le
G_f(x, x^*) = f(x) + f^*(x^*) - \langle x, x^* \rangle$,
formulated in `EReal` via `ℝ≥0∞` summation so both finite and $+\infty$ cases hold unconditionally.
-/
theorem tsum_ennreal_proximalOp_sq_div_le_fenchelYoungGap [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) :
    ((∑' k : ℕ, ENNReal.ofReal
        (‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k) : ℝ≥0∞) : EReal) ≤
      fenchelYoungGap f x xStar := by
  let u : ℕ → ℝ := fun k ↦
    ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
      (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ div_nonneg (sq_nonneg _) (hγ k).le
  have hpart : ∀ N : ℕ, ((∑ k ∈ Finset.range N, ENNReal.ofReal (u k) : ℝ≥0∞) : EReal) ≤
      fenchelYoungGap f x xStar := fun N ↦ by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, u k := Finset.sum_nonneg fun k _ ↦ hu_nonneg k
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hu_nonneg k,
      EReal.coe_ennreal_ofReal, max_eq_left hsum_nonneg]
    exact sum_range_proximalOp_sq_div_le_fenchelYoungGap hf hγ x xStar N
  generalize hG : fenchelYoungGap f x xStar = G
  induction G with
  | top => exact le_top
  | bot =>
    exfalso
    exact not_le_of_gt (EReal.bot_lt_coe 0) (hG ▸ fenchelYoungGap_nonneg hf x xStar)
  | coe r =>
    have hfin_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, u k ≤ r := fun N ↦ by
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, u k := Finset.sum_nonneg fun k _ ↦ hu_nonneg k
      have hN := hG ▸ hpart N
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hu_nonneg k,
        EReal.coe_ennreal_ofReal, max_eq_left hsum_nonneg, EReal.coe_le_coe_iff] at hN
      exact hN
    have hsum : Summable u := summable_of_sum_range_le hu_nonneg hfin_le
    rw [← ENNReal.ofReal_tsum_of_nonneg hu_nonneg hsum,
      EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg hu_nonneg), EReal.coe_le_coe_iff]
    exact hsum.tsum_le_of_sum_range_le hfin_le

/-- Summability and $o(\sqrt{\gamma_k})$ decay on $\mathrm{dom}\, f \times \mathrm{dom}\, f^*$
(Remark 7.5): if $f \in \Gamma_0(X)$ and $(x, x^*) \in \mathrm{dom}\, f \times \mathrm{dom}\, f^*$,
then $\sum_{k=0}^\infty \gamma_k^{-1}\|x - \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*)\|^2$
is summable in $\mathbb{R}$, its sum is bounded above by $G_f(x, x^*)$, and
$\gamma_k^{-1/2}(x - \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*)) \to 0$ as $k \to \infty$. -/
theorem summable_and_tendsto_proximalOp_div_sqrt_of_mem_dom [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    {x xStar : X} (hx : f x ≠ ⊤)
    (hxStar : TauCeti.fenchelConjugate (innerₗ X) f xStar ≠ ⊤) :
    Summable (fun k : ℕ ↦
        ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k) ∧
      ((∑' k : ℕ,
          ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
            (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k : ℝ) : EReal) ≤
        fenchelYoungGap f x xStar ∧
      Tendsto (fun k : ℕ ↦
          (Real.sqrt (γ k))⁻¹ •
            (x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
              (x + γ k • iteratedProxDual f γ x xStar k)))
        atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦
    ‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
      (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ div_nonneg (sq_nonneg _) (hγ k).le
  have hfx_bot : f x ≠ ⊥ := hf.1.1 x
  obtain ⟨y₀, hy₀⟩ := hf.1.2
  have hfS_bot : TauCeti.fenchelConjugate (innerₗ X) f xStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hy₀ xStar
  let gReal : ℝ := (f x).toReal + (TauCeti.fenchelConjugate (innerₗ X) f xStar).toReal -
    ⟪x, xStar⟫_ℝ
  have hG_coe : fenchelYoungGap f x xStar = (gReal : EReal) := by
    rw [fenchelYoungGap_def, ← EReal.coe_toReal hx hfx_bot, ← EReal.coe_toReal hxStar hfS_bot,
      ← EReal.coe_add, ← EReal.coe_sub]
  have hfin_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, u k ≤ gReal := fun N ↦ by
    have hN := sum_range_proximalOp_sq_div_le_fenchelYoungGap hf hγ x xStar N
    rwa [hG_coe, EReal.coe_le_coe_iff] at hN
  have hsum : Summable u := summable_of_sum_range_le hu_nonneg hfin_le
  have htsum_le : ((∑' k : ℕ, u k : ℝ) : EReal) ≤ fenchelYoungGap f x xStar := by
    rw [hG_coe, EReal.coe_le_coe_iff]
    exact hsum.tsum_le_of_sum_range_le hfin_le
  have hnorm_sq : (fun k : ℕ ↦
      ‖(Real.sqrt (γ k))⁻¹ •
        (x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k))‖ ^ 2) = u := by
    funext k
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (hγ k).le, div_eq_inv_mul]
  have htend_sq : Tendsto (fun k : ℕ ↦
      ‖(Real.sqrt (γ k))⁻¹ •
        (x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k))‖ ^ 2) atTop (𝓝 0) := by
    rw [hnorm_sq]
    exact hsum.tendsto_atTop_zero
  have htend_norm : Tendsto (fun k : ℕ ↦
      ‖(Real.sqrt (γ k))⁻¹ •
        (x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
          (x + γ k • iteratedProxDual f γ x xStar k))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum, htsum_le, tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm⟩

/-- Truncating the infinite series in Corollary 7.4 after the first term ($k = 0$) recovers the
single-step Carlier bound $C_{\partial f, \gamma_0}(x, x^*)$ (Remark 7.5). -/
theorem carlierBound_le_tsum_ennreal_proximalOp [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) :
    (carlierBound (TauCeti.subdifferential (innerₗ X) f) (γ 0) x xStar : EReal) ≤
      ((∑' k : ℕ, ENNReal.ofReal
          (‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
            (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k) : ℝ≥0∞) : EReal) := by
  let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (‖x - VariationalAnalysis.proximalOp f ⟨γ k, (hγ k).le⟩
      (x + γ k • iteratedProxDual f γ x xStar k)‖ ^ 2 / γ k)
  have hle : g 0 ≤ ∑' k : ℕ, g k := le_tsum (f := g) 0
  have hg0 : (g 0 : EReal) =
      (carlierBound (TauCeti.subdifferential (innerₗ X) f) (γ 0) x xStar : EReal) := by
    dsimp only [g]
    rw [iteratedProxDual_zero, EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg (sq_nonneg _) (hγ 0).le),
      carlierBound_subdifferential_eq_proximalOp hf (hγ 0) x xStar]
  rw [← hg0]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle

end SeriesLowerBound

/-! ### Examples 7.6 and 7.7: Subspace Indicator and Quadratic Energy -/

section SectionSevenExamples

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma starProjection_orthogonal_eq_zero_of_mem {U : Submodule ℝ X}
    [U.HasOrthogonalProjection] {x : X} (hx : x ∈ U) : Uᗮ.starProjection x = 0 := by
  rw [U.starProjection_orthogonal_val, U.starProjection_eq_self_iff.mpr hx, sub_self]

/-- The extended-real indicator $\iota_U$ of an orthogonally complemented linear subspace
$U \subseteq X$ belongs to $\Gamma_0(X)$. -/
theorem inGamma0_indicatorEReal_subspace (U : Submodule ℝ X) [U.HasOrthogonalProjection] :
    VariationalAnalysis.InGamma0 (MonotoneOperator.indicatorEReal (U : Set X)) := by
  have hcl : IsClosed (U : Set X) := by
    rw [show (U : Set X) = {x : X | U.starProjection x = x} from
      Set.ext fun _ ↦ U.starProjection_eq_self_iff.symm]
    exact isClosed_eq U.starProjection.continuous continuous_id
  have hlsc : LowerSemicontinuous (MonotoneOperator.indicatorEReal (U : Set X)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top =>
      convert isClosed_univ using 1
      ext z; simp
    | bot =>
      rw [show MonotoneOperator.indicatorEReal (U : Set X) ⁻¹' Set.Iic (⊥ : EReal) = ∅ from
        Set.eq_empty_of_forall_notMem fun z hz ↦ by
          simp only [mem_preimage, mem_Iic] at hz
          by_cases hzU : z ∈ U
          · rw [MonotoneOperator.indicatorEReal_of_mem hzU] at hz
            exact EReal.zero_ne_bot (le_bot_iff.mp hz)
          · rw [MonotoneOperator.indicatorEReal_of_notMem hzU] at hz
            exact top_ne_bot (le_bot_iff.mp hz)]
      exact isClosed_empty
    | coe r =>
      by_cases hr : 0 ≤ r
      · rw [show MonotoneOperator.indicatorEReal (U : Set X) ⁻¹' Set.Iic (r : EReal) =
            (U : Set X) from Set.ext fun z ↦ by
          simp only [mem_preimage, mem_Iic, SetLike.mem_coe]
          by_cases hzU : z ∈ U
          · rw [MonotoneOperator.indicatorEReal_of_mem hzU, EReal.coe_nonneg]
            exact ⟨fun _ ↦ hzU, fun _ ↦ hr⟩
          · rw [MonotoneOperator.indicatorEReal_of_notMem hzU]
            exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)), fun h ↦ absurd h hzU⟩]
        exact hcl
      · rw [show MonotoneOperator.indicatorEReal (U : Set X) ⁻¹' Set.Iic (r : EReal) = ∅ from
          Set.eq_empty_of_forall_notMem fun z hz ↦ by
            simp only [mem_preimage, mem_Iic] at hz
            by_cases hzU : z ∈ U
            · rw [MonotoneOperator.indicatorEReal_of_mem hzU, EReal.coe_nonneg] at hz
              exact hr hz
            · rw [MonotoneOperator.indicatorEReal_of_notMem hzU] at hz
              exact not_le_of_gt (EReal.coe_lt_top r) hz]
        exact isClosed_empty
  refine ⟨⟨fun z ↦ ?_, ⟨0, by simp⟩⟩,
    hlsc, ?_⟩
  · by_cases hz : z ∈ U
    · rw [MonotoneOperator.indicatorEReal_of_mem hz]; exact EReal.zero_ne_bot
    · rw [MonotoneOperator.indicatorEReal_of_notMem hz]; exact top_ne_bot
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hx₁ : x₁ ∈ U := by_contra fun hn ↦ EReal.coe_ne_top r₁
      (top_le_iff.mp (by rwa [MonotoneOperator.indicatorEReal_of_notMem hn] at h₁))
    have hx₂ : x₂ ∈ U := by_contra fun hn ↦ EReal.coe_ne_top r₂
      (top_le_iff.mp (by rwa [MonotoneOperator.indicatorEReal_of_notMem hn] at h₂))
    rw [MonotoneOperator.indicatorEReal_of_mem hx₁, EReal.coe_nonneg] at h₁
    rw [MonotoneOperator.indicatorEReal_of_mem hx₂, EReal.coe_nonneg] at h₂
    rw [MonotoneOperator.indicatorEReal_of_mem (U.add_mem (U.smul_mem a hx₁) (U.smul_mem b hx₂)),
      EReal.coe_nonneg]
    positivity

/-- Proximal mapping of $\iota_U$ for an orthogonally complemented linear subspace $U \subseteq X$
and $\gamma > 0$: $\mathrm{prox}_{\gamma \iota_U} = P_U$. -/
theorem proximalOp_indicatorEReal_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℝ} (hγ : 0 < γ) (z : X) :
    VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X)) ⟨γ, hγ.le⟩ z =
      U.starProjection z := by
  have hf := inGamma0_indicatorEReal_subspace U
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (Subtype.mk_lt_mk.mpr hγ),
    TauCeti.mem_subdifferential_iff]
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [MonotoneOperator.indicatorEReal_of_mem (Submodule.starProjection_apply_mem U z)]
    exact EReal.zero_ne_bot
  · rw [MonotoneOperator.indicatorEReal_of_mem (Submodule.starProjection_apply_mem U z)]
    exact EReal.zero_ne_top
  · by_cases hy : y ∈ U
    · rw [MonotoneOperator.indicatorEReal_of_mem (Submodule.starProjection_apply_mem U z),
        MonotoneOperator.indicatorEReal_of_mem hy, zero_add, innerₗ_apply_apply,
        real_inner_smul_right,
        (U.mem_orthogonal (z - U.starProjection z)).mp (U.sub_starProjection_mem_orthogonal z)
          (y - U.starProjection z) (U.sub_mem hy (Submodule.starProjection_apply_mem U z)),
        mul_zero, EReal.coe_zero]
    · rw [MonotoneOperator.indicatorEReal_of_notMem hy]; exact le_top

/-- Closed-form iterated dual sequence for $f = \iota_U$ (Example 7.6, lines 1778–1784): for every
$n \ge 1$,
$a_n^* = \left(\sum_{j=0}^{n-1} \gamma_j^{-1}\right) P_{U^\perp} x + P_{U^\perp} x^* \in U^\perp$.
-/
theorem iteratedProxDual_indicatorEReal_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {n : ℕ} (hn : 1 ≤ n) :
    iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar n =
      (∑ j ∈ Finset.range n, (γ j)⁻¹) • Uᗮ.starProjection x + Uᗮ.starProjection xStar := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [iteratedProxDual_succ _ (fun k ↦ (hγ k).le),
      proximalOp_indicatorEReal_subspace U (hγ m), Finset.sum_range_succ, add_smul]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [Finset.range_zero, Finset.sum_empty, zero_smul, zero_add, iteratedProxDual_zero,
        map_add, map_smul]
      have hsub : x + γ 0 • xStar - (U.starProjection x + γ 0 • U.starProjection xStar) =
          Uᗮ.starProjection x + γ 0 • Uᗮ.starProjection xStar := by
        rw [U.starProjection_orthogonal_val, U.starProjection_orthogonal_val]; module
      rw [hsub, smul_add, ← mul_smul, inv_mul_cancel₀ (hγ 0).ne', one_smul]
    · have ihm := ih hm_pos
      rw [ihm, map_add, map_smul, map_add, map_smul,
        U.starProjection_apply_eq_zero_iff.mpr
          (Submodule.starProjection_apply_mem Uᗮ x),
        U.starProjection_apply_eq_zero_iff.mpr
          (Submodule.starProjection_apply_mem Uᗮ xStar),
        smul_zero, add_zero, smul_zero, add_zero]
      have hsub : x + γ m • ((∑ j ∈ Finset.range m, (γ j)⁻¹) • Uᗮ.starProjection x +
            Uᗮ.starProjection xStar) - U.starProjection x =
          Uᗮ.starProjection x +
            γ m • ((∑ j ∈ Finset.range m, (γ j)⁻¹) • Uᗮ.starProjection x +
              Uᗮ.starProjection xStar) := by
        rw [U.starProjection_orthogonal_val]; abel
      rw [hsub, smul_add, ← mul_smul, inv_mul_cancel₀ (hγ m).ne', one_smul]
      module

/-- Orthogonality membership $a_n^* \in U^\perp$ for all $n \ge 1$ when $f = \iota_U$
(Example 7.6). -/
theorem iteratedProxDual_indicatorEReal_subspace_mem [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {n : ℕ} (hn : 1 ≤ n) :
    iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar n ∈ Uᗮ := by
  rw [iteratedProxDual_indicatorEReal_subspace U hγ x xStar hn]
  exact Uᗮ.add_mem (Uᗮ.smul_mem _ (Submodule.starProjection_apply_mem Uᗮ x))
    (Submodule.starProjection_apply_mem Uᗮ xStar)

/-- First iterated primal point $a_1 = P_U x + \gamma_0 P_U x^*$ for $f = \iota_U$ (Example 7.6,
line 1787). -/
theorem iteratedProxPrimal_indicatorEReal_subspace_zero [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (x xStar : X) :
    iteratedProxPrimal (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar 0 =
      U.starProjection x + γ 0 • U.starProjection xStar := by
  rw [iteratedProxPrimal_def _ (fun k ↦ (hγ k).le), iteratedProxDual_zero,
    proximalOp_indicatorEReal_subspace U (hγ 0), map_add, map_smul]

/-- Subsequent iterated primal points $a_{k+1} = P_U x$ ($k \ge 1$) for $f = \iota_U$
(Example 7.6, line 1789). -/
theorem iteratedProxPrimal_indicatorEReal_subspace_succ [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {k : ℕ} (hk : 1 ≤ k) :
    iteratedProxPrimal (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k =
      U.starProjection x := by
  rw [iteratedProxPrimal_def _ (fun m ↦ (hγ m).le),
    proximalOp_indicatorEReal_subspace U (hγ k),
    iteratedProxDual_indicatorEReal_subspace U hγ x xStar hk,
    map_add, map_smul, map_add, map_smul,
    U.starProjection_apply_eq_zero_iff.mpr (Submodule.starProjection_apply_mem Uᗮ x),
    U.starProjection_apply_eq_zero_iff.mpr (Submodule.starProjection_apply_mem Uᗮ xStar),
    smul_zero, add_zero, smul_zero, add_zero]

/-- Initial series term ($k = 0$) for $f = \iota_U$:
$\gamma_0^{-1} \|P_{U^\perp} x\|^2 + \gamma_0 \|P_U x^*\|^2$ (Example 7.6, line 1794). -/
theorem seriesTerm_indicatorEReal_subspace_zero [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (x xStar : X) :
    ‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
        ⟨γ 0, (hγ 0).le⟩
        (x + γ 0 • iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar 0)‖ ^
      2 / γ 0 =
      (γ 0)⁻¹ * ‖(Uᗮ.starProjection x : X)‖ ^ 2 + γ 0 * ‖(U.starProjection xStar : X)‖ ^ 2 := by
  have hp := iteratedProxPrimal_indicatorEReal_subspace_zero U hγ x xStar
  rw [iteratedProxPrimal_def _ (fun k ↦ (hγ k).le)] at hp
  rw [hp, show x - (U.starProjection x + γ 0 • U.starProjection xStar) =
      Uᗮ.starProjection x - γ 0 • U.starProjection xStar by
      rw [U.starProjection_orthogonal_val]; abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
    (U.mem_orthogonal (Uᗮ.starProjection x)).mp (Submodule.starProjection_apply_mem Uᗮ x)
      (U.starProjection xStar) (Submodule.starProjection_apply_mem U xStar),
    mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_of_nonneg (hγ 0).le, mul_pow]
  field_simp [(hγ 0).ne']

/-- Tail series terms ($k \ge 1$) for $f = \iota_U$:
$\gamma_k^{-1} \|P_{U^\perp} x\|^2$ (Example 7.6, line 1802). -/
theorem seriesTerm_indicatorEReal_subspace_succ [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (x xStar : X) {k : ℕ} (hk : 1 ≤ k) :
    ‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
        ⟨γ k, (hγ k).le⟩
        (x + γ k • iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k)‖ ^
      2 / γ k =
      (γ k)⁻¹ * ‖(Uᗮ.starProjection x : X)‖ ^ 2 := by
  have hp := iteratedProxPrimal_indicatorEReal_subspace_succ U hγ x xStar hk
  rw [iteratedProxPrimal_def _ (fun m ↦ (hγ m).le)] at hp
  rw [hp, U.starProjection_orthogonal_val, div_eq_inv_mul]

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N ↦ le_trans ?_ (le_iSup _ N))
    (iSup_le fun N ↦ ?_)
  · rw [add_comm (f 0), ← Finset.sum_range_succ']
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
  · rw [add_comm (f 0), ← Finset.sum_range_succ']
    exact le_iSup (fun n : ℕ ↦ ∑ i ∈ Finset.range n, f i) (N + 1)

/-- Closed-form series lower bound for $f = \iota_U$ (Example 7.6, line 1807):
$\sum_{k=0}^\infty \gamma_k^{-1} \|x - \mathrm{prox}_{\gamma_k \iota_U}(x + \gamma_k a_k^*)\|^2 =
\gamma_0 \|P_U x^*\|^2 + \left(\sum_{k=0}^\infty \gamma_k^{-1}\right) \|P_{U^\perp} x\|^2$
in `EReal` via `ℝ≥0∞` arithmetic (accommodating both convergent and divergent $\sum \gamma_k^{-1}$).
-/
theorem tsum_ennreal_indicatorEReal_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (x xStar : X) :
    ((∑' k : ℕ, ENNReal.ofReal
        (‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
            ⟨γ k, (hγ k).le⟩
            (x + γ k •
              iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k)‖ ^ 2 /
          γ k) : ℝ≥0∞) : EReal) =
      ((ENNReal.ofReal (γ 0 * ‖(U.starProjection xStar : X)‖ ^ 2) +
          (∑' k : ℕ, ENNReal.ofReal ((γ k)⁻¹)) *
            ENNReal.ofReal (‖(Uᗮ.starProjection x : X)‖ ^ 2) : ℝ≥0∞) : EReal) := by
  congr 1
  let t : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
        ⟨γ k, (hγ k).le⟩
        (x + γ k •
          iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k)‖ ^ 2 /
      γ k)
  change ∑' k : ℕ, t k = _
  rw [ennreal_tsum_eq_zero_add t]
  have ht0 : t 0 = ENNReal.ofReal ((γ 0)⁻¹) * ENNReal.ofReal (‖(Uᗮ.starProjection x : X)‖ ^ 2) +
      ENNReal.ofReal (γ 0 * ‖(U.starProjection xStar : X)‖ ^ 2) := by
    dsimp only [t]
    rw [seriesTerm_indicatorEReal_subspace_zero U hγ x xStar,
      ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (hγ 0).le) (sq_nonneg _))
        (mul_nonneg (hγ 0).le (sq_nonneg _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr (hγ 0).le)]
  have htail : (fun k : ℕ ↦ t (k + 1)) =
      fun k : ℕ ↦ ENNReal.ofReal ((γ (k + 1))⁻¹) *
        ENNReal.ofReal (‖(Uᗮ.starProjection x : X)‖ ^ 2) := by
    funext k
    dsimp only [t]
    rw [seriesTerm_indicatorEReal_subspace_succ U hγ x xStar (by omega : 1 ≤ k + 1),
      ENNReal.ofReal_mul (inv_nonneg.mpr (hγ (k + 1)).le)]
  rw [ht0, htail, ENNReal.tsum_mul_right, add_comm (ENNReal.ofReal ((γ 0)⁻¹) * _), add_assoc,
    ← add_mul, ← ennreal_tsum_eq_zero_add (fun k : ℕ ↦ ENNReal.ofReal ((γ k)⁻¹))]

/-- Strict improvement over Carlier's single-step bound in Example 7.6 (line 1809): whenever
$x \notin U$, the infinite-series lower bound for $f = \iota_U$ is strictly greater than
$C_{\partial \iota_U, \gamma_0}(x, x^*)$. -/
theorem carlierBound_lt_tsum_ennreal_indicatorEReal_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    {x : X} (hx : x ∉ U) (xStar : X) :
    (carlierBound (TauCeti.subdifferential (innerₗ X)
        (MonotoneOperator.indicatorEReal (U : Set X))) (γ 0) x xStar : EReal) <
      ((∑' k : ℕ, ENNReal.ofReal
          (‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
              ⟨γ k, (hγ k).le⟩
              (x + γ k •
                iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k)‖ ^ 2 /
            γ k) : ℝ≥0∞) : EReal) := by
  have hproj_pos : 0 < ‖(Uᗮ.starProjection x : X)‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx ?_)
    rw [U.starProjection_orthogonal_val, sub_eq_zero, eq_comm, U.starProjection_eq_self_iff] at h0
    exact h0
  have hterm1_pos : 0 < (γ 1)⁻¹ * ‖(Uᗮ.starProjection x : X)‖ ^ 2 :=
    mul_pos (inv_pos.mpr (hγ 1)) hproj_pos
  let t : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (‖x - VariationalAnalysis.proximalOp (MonotoneOperator.indicatorEReal (U : Set X))
        ⟨γ k, (hγ k).le⟩
        (x + γ k •
          iteratedProxDual (MonotoneOperator.indicatorEReal (U : Set X)) γ x xStar k)‖ ^ 2 /
      γ k)
  have ht0_eq : (t 0 : EReal) =
      (carlierBound (TauCeti.subdifferential (innerₗ X)
        (MonotoneOperator.indicatorEReal (U : Set X))) (γ 0) x xStar : EReal) := by
    dsimp only [t]
    rw [iteratedProxDual_zero, EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg (sq_nonneg _) (hγ 0).le),
      carlierBound_subdifferential_eq_proximalOp
        (inGamma0_indicatorEReal_subspace U) (hγ 0) x xStar]
  have ht1_eq : t 1 = ENNReal.ofReal ((γ 1)⁻¹ * ‖(Uᗮ.starProjection x : X)‖ ^ 2) := by
    dsimp only [t]
    rw [seriesTerm_indicatorEReal_subspace_succ U hγ x xStar le_rfl]
  have hsum_ge : t 0 + t 1 ≤ ∑' k : ℕ, t k := by
    have h2 : ∑ k ∈ Finset.range 2, t k ≤ ∑' k : ℕ, t k :=
      sum_le_tsum (Finset.range 2)
    simpa [Finset.sum_range_succ] using h2
  have hlt_enn : t 0 < t 0 + t 1 := by
    rw [ht1_eq]
    refine ENNReal.lt_add_right ?_ (ENNReal.ofReal_ne_zero_iff.mpr hterm1_pos)
    dsimp only [t]
    exact ENNReal.ofReal_ne_top
  rw [← ht0_eq]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (lt_of_lt_of_le hlt_enn hsum_ge)

/-- Closed-form iterated dual sequence for $f = \frac{1}{2}\|\cdot\|^2$ and constant step size
$\gamma_k = \gamma > 0$ (Example 7.7, line 1830): for all $n \in \mathbb{N}$,
$a_n^* = \left(1 - \frac{\gamma^n}{(1 + \gamma)^n}\right) x + \frac{\gamma^n}{(1 + \gamma)^n} x^*$.
-/
theorem iteratedProxDual_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) (n : ℕ) :
    iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar n =
      (1 - (γ / (1 + γ)) ^ n) • x + ((γ / (1 + γ)) ^ n) • xStar := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [iteratedProxDual_succ _ (fun _ ↦ hγ.le), ih,
      proximalOp_halfNormSq hγ]
    have hcomb : x + γ • ((1 - (γ / (1 + γ)) ^ m) • x + ((γ / (1 + γ)) ^ m) • xStar) =
        (1 + γ - γ * (γ / (1 + γ)) ^ m) • x + (γ * (γ / (1 + γ)) ^ m) • xStar := by
      module
    have hsub : x + γ • ((1 - (γ / (1 + γ)) ^ m) • x + ((γ / (1 + γ)) ^ m) • xStar) -
        ((1 - (γ / (1 + γ)) ^ (m + 1)) • x + ((γ / (1 + γ)) ^ (m + 1)) • xStar) =
        (γ * (1 - (γ / (1 + γ)) ^ (m + 1))) • x + (γ * (γ / (1 + γ)) ^ (m + 1)) • xStar := by
      rw [pow_succ]
      have hc1 : 1 + γ * (1 - (γ / (1 + γ)) ^ m) - (1 - (γ / (1 + γ)) ^ m * (γ / (1 + γ))) =
          γ * (1 - (γ / (1 + γ)) ^ m * (γ / (1 + γ))) := by
        field_simp [h1γ]; ring
      have hc2 : γ * (γ / (1 + γ)) ^ m - (γ / (1 + γ)) ^ m * (γ / (1 + γ)) =
          γ * ((γ / (1 + γ)) ^ m * (γ / (1 + γ))) := by
        field_simp [h1γ]; ring
      calc x + γ • ((1 - (γ / (1 + γ)) ^ m) • x + ((γ / (1 + γ)) ^ m) • xStar) -
            ((1 - (γ / (1 + γ)) ^ m * (γ / (1 + γ))) • x +
              ((γ / (1 + γ)) ^ m * (γ / (1 + γ))) • xStar)
          = (1 + γ * (1 - (γ / (1 + γ)) ^ m) - (1 - (γ / (1 + γ)) ^ m * (γ / (1 + γ)))) • x +
              (γ * (γ / (1 + γ)) ^ m - (γ / (1 + γ)) ^ m * (γ / (1 + γ))) • xStar := by
              module
        _ = (γ * (1 - (γ / (1 + γ)) ^ m * (γ / (1 + γ)))) • x +
              (γ * ((γ / (1 + γ)) ^ m * (γ / (1 + γ)))) • xStar := by rw [hc1, hc2]
    rw [hcomb, smul_add, smul_smul, smul_smul,
      show (1 + γ)⁻¹ * (1 + γ - γ * (γ / (1 + γ)) ^ m) =
        1 - (γ / (1 + γ)) ^ (m + 1) by
        rw [pow_succ]; field_simp [h1γ],
      show (1 + γ)⁻¹ * (γ * (γ / (1 + γ)) ^ m) = (γ / (1 + γ)) ^ (m + 1) by
        rw [pow_succ]; field_simp [h1γ],
      ← hcomb, hsub, smul_add, smul_smul, smul_smul,
      inv_mul_cancel_left₀ hγ.ne', inv_mul_cancel_left₀ hγ.ne']

/-- Closed-form iterated primal sequence for $f = \frac{1}{2}\|\cdot\|^2$ and constant step size
$\gamma_k = \gamma > 0$ (Example 7.7, line 1820). -/
theorem iteratedProxPrimal_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) (k : ℕ) :
    iteratedProxPrimal VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k =
      (1 + γ)⁻¹ •
        (x + γ • iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k) := by
  rw [iteratedProxPrimal_def _ (fun _ ↦ hγ.le), proximalOp_halfNormSq hγ]

/-- Closed-form $k$-th series term ($k \ge 0$, i.e. $(k + 1)$-th term in $1$-based indexing) for
$f = \frac{1}{2}\|\cdot\|^2$ and constant step size $\gamma > 0$ (Example 7.7, line 1851):
$\gamma^{-1}\|x - \mathrm{prox}_{\gamma f}(x + \gamma a_k^*)\|^2 =
\frac{\gamma^{2k + 1}}{(1 + \gamma)^{2k + 2}} \|x - x^*\|^2$. -/
theorem seriesTerm_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) (k : ℕ) :
    ‖x - VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩
        (x + γ •
          iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k)‖ ^ 2 / γ =
      (γ ^ (2 * k + 1) / (1 + γ) ^ (2 * k + 2)) * ‖x - xStar‖ ^ 2 := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  rw [proximalOp_halfNormSq hγ, iteratedProxDual_halfNormSq hγ x xStar k]
  have hdiff : x - (1 + γ)⁻¹ •
      (x + γ • ((1 - (γ / (1 + γ)) ^ k) • x + ((γ / (1 + γ)) ^ k) • xStar)) =
      (γ ^ (k + 1) / (1 + γ) ^ (k + 1)) • (x - xStar) := by
    have hc : 1 - (1 + γ)⁻¹ * (1 + γ * (1 - (γ / (1 + γ)) ^ k)) =
        γ ^ (k + 1) / (1 + γ) ^ (k + 1) := by
      rw [div_pow, pow_succ γ k, pow_succ (1 + γ) k]
      field_simp [h1γ, pow_ne_zero k h1γ]; ring
    have hc2 : (1 + γ)⁻¹ * (γ * (γ / (1 + γ)) ^ k) = γ ^ (k + 1) / (1 + γ) ^ (k + 1) := by
      rw [div_pow, pow_succ γ k, pow_succ (1 + γ) k]
      field_simp [h1γ, pow_ne_zero k h1γ]
    calc x - (1 + γ)⁻¹ •
          (x + γ • ((1 - (γ / (1 + γ)) ^ k) • x + ((γ / (1 + γ)) ^ k) • xStar))
        = (1 - (1 + γ)⁻¹ * (1 + γ * (1 - (γ / (1 + γ)) ^ k))) • x -
            ((1 + γ)⁻¹ * (γ * (γ / (1 + γ)) ^ k)) • xStar := by module
      _ = (γ ^ (k + 1) / (1 + γ) ^ (k + 1)) • x -
            (γ ^ (k + 1) / (1 + γ) ^ (k + 1)) • xStar := by rw [hc, hc2]
      _ = (γ ^ (k + 1) / (1 + γ) ^ (k + 1)) • (x - xStar) := by module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hpow : (γ ^ (k + 1) / (1 + γ) ^ (k + 1)) ^ 2 / γ =
      γ ^ (2 * k + 1) / (1 + γ) ^ (2 * k + 2) := by
    rw [div_pow, ← pow_mul, ← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by omega, pow_succ γ]
    field_simp [hγ.ne', pow_ne_zero ((k + 1) * 2) h1γ]
  rw [mul_div_right_comm, hpow]

/-- Exact geometric-series sum for $f = \frac{1}{2}\|\cdot\|^2$ and constant step size
$\gamma > 0$ (Example 7.7, line 1857):
$\sum_{k=0}^\infty \gamma^{-1}\|x - \mathrm{prox}_{\gamma f}(x + \gamma a_k^*)\|^2 =
\frac{\gamma}{1 + 2\gamma} \|x - x^*\|^2$. -/
theorem summable_and_tsum_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    Summable (fun k : ℕ ↦
        ‖x - VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩
          (x + γ •
            iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k)‖ ^ 2 / γ) ∧
      (∑' k : ℕ,
          ‖x - VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩
            (x + γ •
              iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k)‖ ^ 2 / γ) =
        (γ / (1 + 2 * γ)) * ‖x - xStar‖ ^ 2 := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have h12γ : 1 + 2 * γ ≠ 0 := by linarith
  let r : ℝ := (γ / (1 + γ)) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (div_pos hγ (by linarith)), div_lt_one (by linarith)]
    linarith
  have hterm : (fun k : ℕ ↦
      ‖x - VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩
        (x + γ •
          iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k)‖ ^ 2 / γ) =
      fun k : ℕ ↦ r ^ k * ((γ / (1 + γ) ^ 2) * ‖x - xStar‖ ^ 2) := by
    funext k
    rw [seriesTerm_halfNormSq hγ x xStar k]
    dsimp only [r]
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ γ (2 * k), pow_add (1 + γ) (2 * k) 2]
    have hpow1γ : (1 + γ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) h1γ
    field_simp [hpow1γ, h1γ]
  rw [hterm]
  have hsum : Summable (fun k : ℕ ↦ r ^ k * ((γ / (1 + γ) ^ 2) * ‖x - xStar‖ ^ 2)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_right _
  refine ⟨hsum, ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
  have h1r : 1 - r = (1 + 2 * γ) / (1 + γ) ^ 2 := by
    dsimp only [r]; field_simp [h1γ]; ring
  rw [h1r]
  field_simp [h1γ, h12γ]

/-- Strict improvement over Carlier's bound in Example 7.7 (line 1859): whenever $x \ne x^*$ and
$\gamma > 0$,
$C_{\partial(\frac{1}{2}\|\cdot\|^2), \gamma}(x, x^*) = \frac{\gamma}{(1 + \gamma)^2}\|x - x^*\|^2 <
\frac{\gamma}{1 + 2\gamma}\|x - x^*\|^2$. -/
theorem carlierBound_lt_tsum_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ)
    {x xStar : X} (hx : x ≠ xStar) :
    carlierBound (TauCeti.subdifferential (innerₗ X) VariationalAnalysis.halfNormSq) γ x xStar <
      ∑' k : ℕ,
        ‖x - VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩
          (x + γ •
            iteratedProxDual VariationalAnalysis.halfNormSq (fun _ ↦ γ) x xStar k)‖ ^ 2 / γ := by
  rw [carlierBound_subdifferential_halfNormSq hγ x xStar,
    (summable_and_tsum_halfNormSq hγ x xStar).2]
  have hnorm_pos : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  refine mul_lt_mul_of_pos_right ?_ hnorm_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hγ]

end SectionSevenExamples

end Papers.arxiv_2206_14872
