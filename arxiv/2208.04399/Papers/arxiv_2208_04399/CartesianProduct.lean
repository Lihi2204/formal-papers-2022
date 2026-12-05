module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2208_04399.PaleyColored
public import Papers.arxiv_2208_04399.SquareNormRegularity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Cartesian Product Rectangles and Generalized von Neumann Estimate

Formalizes the Cartesian product results of `arXiv:2208.04399` under standard Lean axioms:
degree regularity and 4-cycle corners in `G₁ □ G₂`, `rectEdgeCount` (`N`), `rectGraphAvg`
(`N(f₁, f₂, f₃, f₄)`), the generalized von Neumann estimate, the main
rectangle theorem with threshold `ε > 0` depending only on `δ'` and `δ`,
its 4-cycle corollary, and a joint non-vacuity witness on Paley graphs over `ZMod p`.

## Main declarations

* `Papers.arxiv_2208_04399.boxProd_adj_four_corners`, `IsNdlGraph.isRegularOfDegree_boxProd`,
  `rectEdgeCount`, `rectGraphAvg`, `rectGraphAvg_indicator_eq`, `rectGraphAvg_indicator_prod`:
  4-cycles in `G₁ □ G₂`, rectangle edge counts, and normalized graph-weighted rectangle averages.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_rectGraphAvg_le_min_boxNorm2D`,
  `exists_const_abs_rectGraphAvg_sub_min_boxNorm2D_le`: generalized von Neumann estimate.
* `Papers.arxiv_2208_04399.exists_eps_lt_rectEdgeCount_of_max_div_lt`,
  `exists_boxProd_four_cycle_in_subset`, `exists_paleyGraph_zmod_rectEdgeCount_witness`:
  Cartesian product rectangle theorem, 4-cycle corollary, and Paley witness.

## Source correspondence

* `main.tex` (`arXiv:2208.04399`): lines 110–131,
  lines 211–221 (`rectGraphAvg`), lines 282–358, and lines 363–429 (proof of
  ).

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField MeasureTheory

/-! ### 1. Cartesian Product Rectangles and Graph-Weighted Rectangle Average -/

/-- Adjacent pairs `G₁.Adj u₁ u₂` and `G₂.Adj v₁ v₂` determine four pairwise distinct corners
forming a 4-cycle in `G₁ □ G₂`. -/
theorem boxProd_adj_four_corners {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ u₂ : V₁} {v₁ v₂ : V₂} (hu : G₁.Adj u₁ u₂) (hv : G₂.Adj v₁ v₂) :
    [(u₁, v₁), (u₁, v₂), (u₂, v₂), (u₂, v₁)].Nodup ∧
      (G₁ □ G₂).Adj (u₁, v₁) (u₁, v₂) ∧ (G₁ □ G₂).Adj (u₁, v₂) (u₂, v₂) ∧
      (G₁ □ G₂).Adj (u₂, v₂) (u₂, v₁) ∧ (G₁ □ G₂).Adj (u₂, v₁) (u₁, v₁) := by
  have hne₁ : u₁ ≠ u₂ := G₁.ne_of_adj hu; have hne₂ : v₁ ≠ v₂ := G₂.ne_of_adj hv
  exact ⟨by simp [hne₁, hne₂, hne₂.symm], boxProd_adj_right.mpr hv, boxProd_adj_left.mpr hu,
    boxProd_adj_right.mpr hv.symm, boxProd_adj_left.mpr hu.symm⟩

private theorem sum_interedges_eq_sum_filter_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V × V → ℝ) : (∑ e ∈ G.toDigraph.interedges univ univ, φ e) =
      ∑ u₁ : V, ∑ u₂ ∈ univ.filter (G.Adj u₁), φ (u₁, u₂) := by
  rw [show G.toDigraph.interedges univ univ = (univ ×ˢ univ).filter fun e ↦ G.Adj e.1 e.2 by
    ext ⟨u, v⟩; simp [Digraph.mem_interedges_iff], sum_filter, sum_product]
  exact sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm

private theorem sum_interedges_toDigraph_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (φ : V × V → ℝ) : (∑ e ∈ G.toDigraph.interedges univ univ, φ e.swap) =
      ∑ e ∈ G.toDigraph.interedges univ univ, φ e := by
  refine sum_bij (fun e _ ↦ e.swap) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun e he ↦ ⟨e.swap, ?_, Prod.swap_swap e⟩) (fun _ _ ↦ rfl) <;>
    (rw [Digraph.mem_interedges_iff] at he ⊢; exact ⟨he.2.1, he.1, he.2.2.symm⟩)

private theorem sum_interedges_indicator_eq_edgeCountBetween {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) : (∑ e ∈ G.toDigraph.interedges univ univ,
      (A : Set V).indicator (1 : V → ℝ) e.1 * (B : Set V).indicator 1 e.2) =
      (G.edgeCountBetween A B : ℝ) := by
  classical
  have hpt (e : V × V) : (A : Set V).indicator (1 : V → ℝ) e.1 * (B : Set V).indicator 1 e.2 =
      if e.1 ∈ A ∧ e.2 ∈ B then 1 else 0 := by
    by_cases h₁ : e.1 ∈ A <;> by_cases h₂ : e.2 ∈ B <;> simp [h₁, h₂]
  simp_rw [hpt, sum_boole, G.edgeCountBetween_eq_card_filter]
  congr 2; ext ⟨u, v⟩; simp [Digraph.mem_interedges_iff, and_assoc, and_comm]

private theorem indicator_coe_inter {V : Type*} [DecidableEq V] (X Y : Finset V) (a : V) :
    ((X ∩ Y : Finset V) : Set V).indicator (1 : V → ℝ) a =
      (X : Set V).indicator 1 a * (Y : Set V).indicator 1 a := by
  by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;> simp [hx, hy]

section BoxProdAndRectAvg
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- The Cartesian product `G₁ □ G₂` of `(n₁, d₁, λ₁)`- and `(n₂, d₂, λ₂)`-graphs is
`(d₁ + d₂)`-regular. -/
theorem IsNdlGraph.isRegularOfDegree_boxProd {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [LocallyFinite (G₁ □ G₂)] {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ}
    (hG₁ : IsNdlGraph G₁ n₁ d₁ lam₁) (hG₂ : IsNdlGraph G₂ n₂ d₂ lam₂) :
    (G₁ □ G₂).IsRegularOfDegree (d₁ + d₂) := by
  have hcongr (l₁ l₂ : (G₁ □ G₂).LocallyFinite) :
      @SimpleGraph.IsRegularOfDegree _ (G₁ □ G₂) l₁ (d₁ + d₂) ↔
        @SimpleGraph.IsRegularOfDegree _ (G₁ □ G₂) l₂ (d₁ + d₂) := by
    obtain rfl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; rfl
  classical
  rw [hcongr _ inferInstance]; intro p
  rw [degree_boxProd, hG₁.isRegularOfDegree p.1, hG₂.isRegularOfDegree p.2]

/-- Number of directed edge pairs of `G₁` and `G₂` whose four Cartesian corners all lie in `S`. -/
noncomputable def rectEdgeCount (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S : Finset (V₁ × V₂)) : ℕ := by
  classical
  exact #((G₁.toDigraph.interedges univ univ ×ˢ G₂.toDigraph.interedges univ univ).filter
    fun q ↦ (q.1.1, q.2.1) ∈ S ∧ (q.1.1, q.2.2) ∈ S ∧ (q.1.2, q.2.1) ∈ S ∧ (q.1.2, q.2.2) ∈ S)

/-- Definitional expansion of `rectEdgeCount` under decidable vertex equality. -/
theorem rectEdgeCount_def [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (S : Finset (V₁ × V₂)) : rectEdgeCount G₁ G₂ S =
      #((G₁.toDigraph.interedges univ univ ×ˢ G₂.toDigraph.interedges univ univ).filter
        fun q ↦ (q.1.1, q.2.1) ∈ S ∧ (q.1.1, q.2.2) ∈ S ∧
          (q.1.2, q.2.1) ∈ S ∧ (q.1.2, q.2.2) ∈ S) := by
  classical simp only [rectEdgeCount]; congr 1; ext q; simp

/-- Indicator-sum representation of `rectEdgeCount` over directed edges of `G₁` and `G₂`. -/
theorem rectEdgeCount_eq_sum_indicator (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S : Finset (V₁ × V₂)) : (rectEdgeCount G₁ G₂ S : ℝ) =
      ∑ e₁ ∈ G₁.toDigraph.interedges univ univ, ∑ e₂ ∈ G₂.toDigraph.interedges univ univ,
        (S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) (e₁.1, e₂.1) *
          (S : Set (V₁ × V₂)).indicator 1 (e₁.1, e₂.2) *
          (S : Set (V₁ × V₂)).indicator 1 (e₁.2, e₂.1) *
          (S : Set (V₁ × V₂)).indicator 1 (e₁.2, e₂.2) := by
  classical
  rw [rectEdgeCount_def, ← sum_boole, sum_product]
  refine sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h₁ : (e₁.1, e₂.1) ∈ S <;> by_cases h₂ : (e₁.1, e₂.2) ∈ S <;>
    by_cases h₃ : (e₁.2, e₂.1) ∈ S <;> by_cases h₄ : (e₁.2, e₂.2) ∈ S <;> simp [h₁, h₂, h₃, h₄]

/-- Adjacency-filtered sum representation of `rectEdgeCount` under decidable adjacency. -/
theorem rectEdgeCount_eq_sum_adj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Finset (V₁ × V₂)) :
    (rectEdgeCount G₁ G₂ S : ℝ) = ∑ u₁ : V₁, ∑ u₂ ∈ univ.filter (G₁.Adj u₁),
      ∑ v₁ : V₂, ∑ v₂ ∈ univ.filter (G₂.Adj v₁),
        (S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) (u₁, v₁) *
          (S : Set (V₁ × V₂)).indicator 1 (u₁, v₂) *
          (S : Set (V₁ × V₂)).indicator 1 (u₂, v₁) *
          (S : Set (V₁ × V₂)).indicator 1 (u₂, v₂) := by
  rw [rectEdgeCount_eq_sum_indicator, sum_interedges_eq_sum_filter_adj G₁]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_interedges_eq_sum_filter_adj G₂ _

/-- Graph-weighted rectangle expectation $N(f_1, f_2, f_3, f_4)$ normalized by
$|V_1| d_1 |V_2| d_2$. -/
noncomputable def rectGraphAvg (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) : ℝ :=
  ((Fintype.card V₁ : ℝ) * (d₁ : ℝ) * (Fintype.card V₂ : ℝ) * (d₂ : ℝ))⁻¹ *
    ∑ e₁ ∈ G₁.toDigraph.interedges univ univ, ∑ e₂ ∈ G₂.toDigraph.interedges univ univ,
      f₁ (e₁.1, e₂.1) * f₂ (e₁.1, e₂.2) * f₃ (e₁.2, e₂.1) * f₄ (e₁.2, e₂.2)

/-- Definitional expansion of `rectGraphAvg`. -/
theorem rectGraphAvg_def (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) : rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄ =
      ((Fintype.card V₁ : ℝ) * (d₁ : ℝ) * (Fintype.card V₂ : ℝ) * (d₂ : ℝ))⁻¹ *
        ∑ e₁ ∈ G₁.toDigraph.interedges univ univ, ∑ e₂ ∈ G₂.toDigraph.interedges univ univ,
          f₁ (e₁.1, e₂.1) * f₂ (e₁.1, e₂.2) * f₃ (e₁.2, e₂.1) * f₄ (e₁.2, e₂.2) := by rfl

/-- Bridge between `rectGraphAvg` of the `{0, 1}`-indicator of `S` and `rectEdgeCount G₁ G₂ S`. -/
theorem rectGraphAvg_indicator_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ}
    (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂) (S : Finset (V₁ × V₂)) :
    rectGraphAvg G₁ d₁ G₂ d₂
        ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ)) ((S : Set (V₁ × V₂)).indicator 1)
        ((S : Set (V₁ × V₂)).indicator 1) ((S : Set (V₁ × V₂)).indicator 1) =
      (rectEdgeCount G₁ G₂ S : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
  rw [rectGraphAvg_def, ← rectEdgeCount_eq_sum_indicator, hn₁, hn₂, div_eq_inv_mul]; ring

/-- Symmetry of `rectGraphAvg` under reversing edges of the undirected graph `G₁`. -/
theorem rectGraphAvg_swap_first (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectGraphAvg G₁ d₁ G₂ d₂ f₃ f₄ f₁ f₂ = rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄ := by
  rw [rectGraphAvg_def, rectGraphAvg_def]; congr 1; rw [← sum_interedges_toDigraph_swap G₁]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp; ring

/-- Symmetry of `rectGraphAvg` under reversing edges of the undirected graph `G₂`. -/
theorem rectGraphAvg_swap_second (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectGraphAvg G₁ d₁ G₂ d₂ f₂ f₁ f₄ f₃ = rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄ := by
  rw [rectGraphAvg_def, rectGraphAvg_def]; congr 1; refine sum_congr rfl fun _ _ ↦ ?_
  rw [← sum_interedges_toDigraph_swap G₂]; exact sum_congr rfl fun _ _ ↦ by dsimp; ring

/-- Multilinear Boolean-cube expansion of `rectGraphAvg` on `(g + h)` in all four slots. -/
theorem rectGraphAvg_add_self (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (g h : V₁ × V₂ → ℝ) : rectGraphAvg G₁ d₁ G₂ d₂ (g + h) (g + h) (g + h) (g + h) =
      ∑ ω : Fin 4 → Bool, rectGraphAvg G₁ d₁ G₂ d₂ (if ω 0 then g else h) (if ω 1 then g else h)
        (if ω 2 then g else h) (if ω 3 then g else h) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    ⟨fun ⟨b₀, b₁, b₂, b₃⟩ i ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃,
      fun ω ↦ (ω 0, ω 1, ω 2, ω 3), fun ⟨_, _, _, _⟩ ↦ rfl, fun ω ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, rectGraphAvg_def, Pi.add_apply, ← mul_add, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Factorization of `rectGraphAvg` across four Cartesian-product `{0, 1}`-indicators into
normalized `edgeCountBetween` factors on `G₁` and `G₂`. -/
theorem rectGraphAvg_indicator_prod [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (d₁ : ℕ) (G₂ : SimpleGraph V₂) (d₂ : ℕ)
    (B₁ B₂ B₃ B₄ : Finset V₁) (C₁ C₂ C₃ C₄ : Finset V₂) :
    rectGraphAvg G₁ d₁ G₂ d₂
        (((B₁ ×ˢ C₁ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ))
        (((B₂ ×ˢ C₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1)
        (((B₃ ×ˢ C₃ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1)
        (((B₄ ×ˢ C₄ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1) =
      ((G₁.edgeCountBetween (B₁ ∩ B₂) (B₃ ∩ B₄) : ℝ) / ((Fintype.card V₁ : ℝ) * (d₁ : ℝ))) *
        ((G₂.edgeCountBetween (C₁ ∩ C₃) (C₂ ∩ C₄) : ℝ) /
          ((Fintype.card V₂ : ℝ) * (d₂ : ℝ))) := by
  have hp (B : Finset V₁) (C : Finset V₂) (a : V₁) (c : V₂) :
      ((B ×ˢ C : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) (a, c) =
        (B : Set V₁).indicator 1 a * (C : Set V₂).indicator 1 c := by
    by_cases ha : a ∈ B <;> by_cases hc : c ∈ C <;> simp [ha, hc]
  rw [div_eq_inv_mul, div_eq_inv_mul, ← sum_interedges_indicator_eq_edgeCountBetween,
    ← sum_interedges_indicator_eq_edgeCountBetween, rectGraphAvg_def, mul_mul_mul_comm]
  refine congrArg₂ (· * ·) (by simp only [mul_inv]; ring) ?_; simp_rw [sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    simp only [hp, indicator_coe_inter]; ring

end BoxProdAndRectAvg

/-! ### 2. Generalized von Neumann Inequality -/

/-- Every `(n, d, λ)`-graph automatically satisfies `IsNdlGraph G n d (min lam d)`. -/
theorem IsNdlGraph.min_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) : IsNdlGraph G n d (min lam (d : ℝ)) := by
  classical
  exact isNdlGraph_iff.mpr ⟨hG.card_eq, le_min hG.lam_nonneg (Nat.cast_nonneg d),
    hG.isRegularOfDegree, fun i hi ↦ le_min (hG.abs_adjEigenvalues_le hi)
      (isRegularOfDegree_abs_adjEigenvalues_le hG.isRegularOfDegree i)⟩

private theorem card_interedges_toDigraph_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) :
    #(G.toDigraph.interedges univ univ) = n * d := by
  classical
  rw [Digraph.card_interedges_univ,
    (toDigraph_isRegularOfDegree_iff.mpr hG.isRegularOfDegree).arcCount_eq, hG.card_eq]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private theorem univExpect_mul_sq {V : Type*} [Fintype V] (g₁ g₂ : V → ℝ) :
    univExpect (fun x : V ↦ g₁ x * g₂ x) ^ 2 = ((Fintype.card V : ℝ) ^ 2)⁻¹ *
      ∑ x : V, ∑ y : V, (g₁ x * g₁ y) * (g₂ x * g₂ y) := by
  rw [univExpect_def, mul_pow, inv_pow, sq (∑ x : V, _), sum_mul]
  exact congrArg₂ (· * ·) rfl (sum_congr rfl fun _ _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)

private theorem abs_interedge_avg_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d)
    (f g : V → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |((n : ℝ) * (d : ℝ))⁻¹ * (∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) -
        univExpect f * univExpect g| ≤ min lam (d : ℝ) / (d : ℝ) := by
  let lam' : ℝ := min lam (d : ℝ); have hG' : IsNdlGraph G n d lam' := hG.min_degree
  have hn_pos : (0 : ℝ) < n := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hnd_pos := mul_pos hn_pos hd_pos
  have hmix := hG'.abs_sum_interedges_sub_le f g; rw [hG.card_eq] at hmix
  have hl2 : univL2Norm f * univL2Norm g ≤ (n : ℝ) :=
    (mul_le_mul (hG.card_eq ▸ univL2Norm_le_sqrt_card_of_forall_abs_le hf)
      (hG.card_eq ▸ univL2Norm_le_sqrt_card_of_forall_abs_le hg)
      (univL2Norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le)
  have hsub := hmix.trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hl2 hG'.lam_nonneg))
  rw [show ((n : ℝ) * (d : ℝ))⁻¹ * (∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) -
      univExpect f * univExpect g = ((n : ℝ) * (d : ℝ))⁻¹ *
        ((∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) -
          (d : ℝ) * (n : ℝ) * univExpect f * univExpect g) by
      rw [mul_sub]; congr 1; field_simp [hn_pos.ne', hd_pos.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hnd_pos)]
  exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hnd_pos.le)).trans_eq
    (by dsimp [lam']; field_simp [hn_pos.ne', hd_pos.ne'])

private theorem sq_interedge_avg_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d) (f g : V → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    (((n : ℝ) * (d : ℝ))⁻¹ * ∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) ^ 2 ≤
      univExpect f ^ 2 + 3 * (min lam (d : ℝ) / (d : ℝ)) := by
  let X : ℝ := ((n : ℝ) * (d : ℝ))⁻¹ * ∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2
  let A : ℝ := univExpect f * univExpect g; let r : ℝ := min lam (d : ℝ) / (d : ℝ)
  have hXA : |X - A| ≤ r := abs_interedge_avg_sub_le hG hd f g hf hg
  have hEg : |univExpect g| ≤ 1 := abs_univExpect_le_of_forall_abs_le hg
  have hA_abs : |A| ≤ 1 := abs_mul_le_one (abs_univExpect_le_of_forall_abs_le hf) hEg
  have hr0 : 0 ≤ r := div_nonneg hG.min_degree.lam_nonneg (Nat.cast_nonneg d)
  have hr1 : r ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (min_le_right lam (d : ℝ))
  have hX_abs : |X| ≤ |A| + r :=
    (show X = (X - A) + A by ring) ▸ (abs_add_le (X - A) A).trans (by linarith)
  have hEg_sq : univExpect g ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hEg 2
  have hA_sq : |A| ^ 2 ≤ univExpect f ^ 2 := by
    rw [sq_abs]; dsimp [A]; rw [mul_pow]; nlinarith [sq_nonneg (univExpect f)]
  nlinarith [(sq_abs X).symm.trans_le (pow_le_pow_left₀ (abs_nonneg X) hX_abs 2)]

private theorem sq_inv_card_mul_sum_le {α : Type*} {s : Finset α} (hs : 0 < (#s : ℝ))
    (F U : α → ℝ) (C : ℝ) (hpt : ∀ x ∈ s, F x ^ 2 ≤ U x + C) :
    ((#s : ℝ)⁻¹ * ∑ x ∈ s, F x) ^ 2 ≤ ((#s : ℝ)⁻¹ * ∑ x ∈ s, U x) + C := by
  have hcs : (#s : ℝ)⁻¹ ^ 2 * (∑ x ∈ s, F x) ^ 2 ≤ (#s : ℝ)⁻¹ * ∑ x ∈ s, F x ^ 2 :=
    (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := s) (f := F))
      (sq_nonneg _)).trans_eq (by field_simp [hs.ne'])
  rw [mul_pow]; exact hcs.trans ((mul_le_mul_of_nonneg_left (sum_le_sum hpt)
    (inv_nonneg.mpr hs.le)).trans_eq
    (by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hs.ne']))

section FixedPair
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ}

/-- Fourth-power generalized von Neumann bound controlling
`|rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ^ 4` by `rectUniformAvg f₁ f₁ f₁ f₁` plus spectral
ratios. -/
theorem IsNdlGraph.pow_four_rectGraphAvg_le_rectUniformAvg_add
    (hG₁ : IsNdlGraph G₁ n₁ d₁ lam₁) (hG₂ : IsNdlGraph G₂ n₂ d₂ lam₂) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ} (hf₁ : ∀ p, |f₁ p| ≤ 1)
    (hf₂ : ∀ p, |f₂ p| ≤ 1) (hf₃ : ∀ p, |f₃ p| ≤ 1) (hf₄ : ∀ p, |f₄ p| ≤ 1) :
    |rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ^ 4 ≤
      rectUniformAvg f₁ f₁ f₁ f₁ + 15 * (min lam₁ (d₁ : ℝ) / (d₁ : ℝ)) +
        3 * (min lam₂ (d₂ : ℝ) / (d₂ : ℝ)) := by
  have hn₁_pos : (0 : ℝ) < n₁ := hG₁.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hc₂ : (0 : ℝ) < (n₂ : ℝ) * (d₂ : ℝ) :=
    mul_pos (hG₂.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hd₂)
  let E₁ := G₁.toDigraph.interedges univ univ; let E₂ := G₂.toDigraph.interedges univ univ
  have hcard₂ : (#E₂ : ℝ) = (n₂ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast card_interedges_toDigraph_univ hG₂
  let r₁ : ℝ := min lam₁ (d₁ : ℝ) / (d₁ : ℝ); let r₂ : ℝ := min lam₂ (d₂ : ℝ) / (d₂ : ℝ)
  have hr₁_0 : 0 ≤ r₁ := div_nonneg hG₁.min_degree.lam_nonneg (Nat.cast_nonneg d₁)
  have hr₁_1 : r₁ ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd₁)).mpr (min_le_right _ _)
  let X₂ : V₂ × V₂ → ℝ := fun e₂ ↦ ((n₁ : ℝ) * (d₁ : ℝ))⁻¹ *
    ∑ e₁ ∈ E₁, (f₁ (e₁.1, e₂.1) * f₂ (e₁.1, e₂.2)) * (f₃ (e₁.2, e₂.1) * f₄ (e₁.2, e₂.2))
  have hN_eq : rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄ = (#E₂ : ℝ)⁻¹ * ∑ e₂ ∈ E₂, X₂ e₂ := by
    rw [hcard₂, rectGraphAvg_def, hG₁.card_eq, hG₂.card_eq, sum_comm]
    dsimp only [X₂, E₁, E₂]; rw [← mul_sum, ← mul_assoc]
    exact congrArg₂ (· * ·) (by simp only [mul_inv_rev]; ring)
      (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
  let Y : ℝ := (#E₂ : ℝ)⁻¹ * ∑ e₂ ∈ E₂, univExpect (fun a : V₁ ↦ f₁ (a, e₂.1) * f₂ (a, e₂.2)) ^ 2
  have hN_sq : rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄ ^ 2 ≤ Y + 3 * r₁ := by
    rw [hN_eq]; exact sq_inv_card_mul_sum_le (hcard₂ ▸ hc₂) X₂ _ (3 * r₁) fun e₂ _ ↦
      sq_interedge_avg_le hG₁ hd₁ (fun a ↦ f₁ (a, e₂.1) * f₂ (a, e₂.2))
        (fun b ↦ f₃ (b, e₂.1) * f₄ (b, e₂.2))
        (fun a ↦ abs_mul_le_one (hf₁ (a, e₂.1)) (hf₂ (a, e₂.2)))
        (fun b ↦ abs_mul_le_one (hf₃ (b, e₂.1)) (hf₄ (b, e₂.2)))
  have hY_0 : 0 ≤ Y := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_1 : Y ≤ 1 := by
    dsimp only [Y]; rw [inv_mul_le_iff₀ (hcard₂ ▸ hc₂), mul_one]
    refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun e₂ _ ↦ ?_).trans_eq (by simp)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_univExpect_le_of_forall_abs_le (V := V₁) fun a ↦
        abs_mul_le_one (hf₁ (a, e₂.1)) (hf₂ (a, e₂.2))) 2
  have hpow4_Y : |rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ^ 4 ≤ Y ^ 2 + 15 * r₁ := by
    rw [(show |rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ^ 4 =
      (|rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ^ 2) ^ 2 by ring), sq_abs]
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) hN_sq 2]
  let Z : V₁ × V₁ → ℝ := fun p ↦ ((n₂ : ℝ) * (d₂ : ℝ))⁻¹ *
    ∑ e₂ ∈ E₂, (f₁ (p.1, e₂.1) * f₁ (p.2, e₂.1)) * (f₂ (p.1, e₂.2) * f₂ (p.2, e₂.2))
  have hcard₁ : (#(univ : Finset (V₁ × V₁)) : ℝ) = (n₁ : ℝ) ^ 2 := by
    simp [Fintype.card_prod, hG₁.card_eq, sq]
  have hY_eq : Y = (#(univ : Finset (V₁ × V₁)) : ℝ)⁻¹ * ∑ p : V₁ × V₁, Z p := by
    dsimp only [Y, Z]; rw [hcard₁, hcard₂]
    simp_rw [univExpect_mul_sq, hG₁.card_eq, ← Fintype.sum_prod_type', ← mul_sum, ← mul_assoc]
    rw [mul_comm (((n₂ : ℝ) * (d₂ : ℝ))⁻¹)]; exact congrArg₂ (· * ·) rfl sum_comm
  have hM_eq : (#(univ : Finset (V₁ × V₁)) : ℝ)⁻¹ * (∑ p : V₁ × V₁,
      univExpect (fun c : V₂ ↦ f₁ (p.1, c) * f₁ (p.2, c)) ^ 2) = rectUniformAvg f₁ f₁ f₁ f₁ := by
    rw [hcard₁, rectUniformAvg_def, hG₁.card_eq, hG₂.card_eq, Fintype.sum_prod_type]
    simp_rw [univExpect_mul_sq, hG₂.card_eq, ← mul_sum, ← mul_assoc]
    exact congrArg₂ (· * ·) (by simp only [mul_inv_rev]; ring) rfl
  have hY_sq : Y ^ 2 ≤ rectUniformAvg f₁ f₁ f₁ f₁ + 3 * r₂ := by
    rw [hY_eq, ← hM_eq]
    exact sq_inv_card_mul_sum_le (hcard₁ ▸ sq_pos_of_pos hn₁_pos) Z _ (3 * r₂) fun p _ ↦
      sq_interedge_avg_le hG₂ hd₂ (fun c ↦ f₁ (p.1, c) * f₁ (p.2, c))
        (fun d ↦ f₂ (p.1, d) * f₂ (p.2, d))
        (fun c ↦ abs_mul_le_one (hf₁ (p.1, c)) (hf₁ (p.2, c)))
        (fun d ↦ abs_mul_le_one (hf₂ (p.1, d)) (hf₂ (p.2, d)))
  linarith

/-- Generalized von Neumann inequality for `(nᵢ, dᵢ, λᵢ)`-graphs bounding
`|rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄|` by
`min_j ‖f_j‖_□ + 3 * (max (λ₁ / d₁) (λ₂ / d₂)) ^ (1 / 4)`. -/
theorem IsNdlGraph.abs_rectGraphAvg_le_min_boxNorm2D
    (hG₁ : IsNdlGraph G₁ n₁ d₁ lam₁) (hG₂ : IsNdlGraph G₂ n₂ d₂ lam₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ}
    (hf₁ : ∀ p, |f₁ p| ≤ 1) (hf₂ : ∀ p, |f₂ p| ≤ 1)
    (hf₃ : ∀ p, |f₃ p| ≤ 1) (hf₄ : ∀ p, |f₄ p| ≤ 1) :
    |rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| ≤
      min (min (boxNorm2D f₁) (boxNorm2D f₂)) (min (boxNorm2D f₃) (boxNorm2D f₄)) +
        3 * (max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))) ^ (1 / 4 : ℝ) := by
  let M : ℝ := max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))
  have hM0 : 0 ≤ M := le_max_of_le_left (div_nonneg hG₁.lam_nonneg (Nat.cast_nonneg d₁))
  have hr₁ : min lam₁ (d₁ : ℝ) / (d₁ : ℝ) ≤ M :=
    (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg d₁)).trans (le_max_left _ _)
  have hr₂ : min lam₂ (d₂ : ℝ) / (d₂ : ℝ) ≤ M :=
    (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg d₂)).trans (le_max_right _ _)
  let v : ℝ := 3 * M ^ (1 / 4 : ℝ)
  have hv : 0 ≤ v := mul_nonneg (by positivity) (Real.rpow_nonneg hM0 _)
  have hv4 : v ^ 4 = 81 * M := by
    dsimp [v]; rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 4 : ℝ)), ← Real.rpow_mul hM0]; norm_num
  have hfirst {g₁ g₂ g₃ g₄ : V₁ × V₂ → ℝ} (hg₁ : ∀ p, |g₁ p| ≤ 1) (hg₂ : ∀ p, |g₂ p| ≤ 1)
      (hg₃ : ∀ p, |g₃ p| ≤ 1) (hg₄ : ∀ p, |g₄ p| ≤ 1) :
      |rectGraphAvg G₁ d₁ G₂ d₂ g₁ g₂ g₃ g₄| ≤ boxNorm2D g₁ + v := by
    have hu : 0 ≤ boxNorm2D g₁ := boxNorm2D_nonneg g₁
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (add_nonneg hu hv) ?_
    have hp4 := hG₁.pow_four_rectGraphAvg_le_rectUniformAvg_add hG₂ hd₁ hd₂ hg₁ hg₂ hg₃ hg₄
    rw [← boxNorm2D_pow_four] at hp4
    nlinarith [mul_nonneg hu hv, sq_nonneg (boxNorm2D g₁), sq_nonneg v]
  rw [← sub_le_iff_le_add]; refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> rw [sub_le_iff_le_add]
  · exact hfirst hf₁ hf₂ hf₃ hf₄
  · rw [← rectGraphAvg_swap_second]; exact hfirst hf₂ hf₁ hf₄ hf₃
  · rw [← rectGraphAvg_swap_first]; exact hfirst hf₃ hf₄ hf₁ hf₂
  · rw [← rectGraphAvg_swap_first, ← rectGraphAvg_swap_second]; exact hfirst hf₄ hf₃ hf₂ hf₁

end FixedPair

/-- Universal-constant asymptotic form of the generalized von Neumann estimate. -/
theorem exists_const_abs_rectGraphAvg_sub_min_boxNorm2D_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
      {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ}
      {f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ},
      IsNdlGraph G₁ n₁ d₁ lam₁ → IsNdlGraph G₂ n₂ d₂ lam₂ → 0 < d₁ → 0 < d₂ →
      (∀ p, |f₁ p| ≤ 1) → (∀ p, |f₂ p| ≤ 1) → (∀ p, |f₃ p| ≤ 1) → (∀ p, |f₄ p| ≤ 1) →
      |rectGraphAvg G₁ d₁ G₂ d₂ f₁ f₂ f₃ f₄| -
        min (min (boxNorm2D f₁) (boxNorm2D f₂)) (min (boxNorm2D f₃) (boxNorm2D f₄)) ≤
        C * (max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))) ^ (1 / 4 : ℝ) :=
  ⟨3, by positivity, fun hG₁ hG₂ hd₁ hd₂ hf₁ hf₂ hf₃ hf₄ ↦
    sub_le_iff_le_add'.mpr (hG₁.abs_rectGraphAvg_le_min_boxNorm2D hG₂ hd₁ hd₂ hf₁ hf₂ hf₃ hf₄)⟩

/-! ### 3. Main Cartesian Product Rectangle Counting Theorem and Paley Witness -/

private noncomputable abbrev prodInd {V₁ V₂ : Type*} (B : Finset V₁) (C : Finset V₂) :
    V₁ × V₂ → ℝ := ((B ×ˢ C : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1

private theorem abs_univExpect_indicator_le_one {V : Type*} [Fintype V] [Nonempty V]
    (A : Finset V) : |univExpect ((A : Set V).indicator (1 : V → ℝ))| ≤ 1 :=
  abs_univExpect_le_of_forall_abs_le fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]

private theorem abs_edgeCount_div_sub_univExpect_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d)
    (X Y : Finset V) : |(G.edgeCountBetween X Y : ℝ) / ((Fintype.card V : ℝ) * (d : ℝ)) -
      univExpect ((X : Set V).indicator (1 : V → ℝ)) *
        univExpect ((Y : Set V).indicator 1)| ≤ min lam (d : ℝ) / (d : ℝ) := by
  rw [hG.card_eq, div_eq_inv_mul, ← sum_interedges_indicator_eq_edgeCountBetween]
  exact abs_interedge_avg_sub_le hG hd _ _
    (fun x ↦ by by_cases hx : x ∈ X <;> simp [hx]) (fun y ↦ by by_cases hy : y ∈ Y <;> simp [hy])

private theorem abs_mul_sub_mul_le {α₁ α₂ β₁ β₂ r₁ r₂ M : ℝ}
    (he₁ : |α₁ - β₁| ≤ r₁) (he₂ : |α₂ - β₂| ≤ r₂) (hβ₁ : |β₁| ≤ 1) (hβ₂ : |β₂| ≤ 1)
    (hr₂ : r₂ ≤ 1) (hr₁M : r₁ ≤ M) (hr₂M : r₂ ≤ M) : |α₁ * α₂ - β₁ * β₂| ≤ 3 * M := by
  have htri : |α₁ * α₂ - β₁ * β₂| ≤
      |α₁ - β₁| * |β₂| + |β₁| * |α₂ - β₂| + |α₁ - β₁| * |α₂ - β₂| := by
    rw [show α₁ * α₂ - β₁ * β₂ = (α₁ - β₁) * β₂ + β₁ * (α₂ - β₂) + (α₁ - β₁) * (α₂ - β₂) by ring]
    exact (abs_add_le _ _).trans (by
      simp only [← abs_mul]; linarith [abs_add_le ((α₁ - β₁) * β₂) (β₁ * (α₂ - β₂))])
  nlinarith [abs_nonneg (α₁ - β₁), abs_nonneg (α₂ - β₂), abs_nonneg β₁, abs_nonneg β₂]

private theorem quad_sum_linear_comb {α ι W : Type*} (X : Finset α) (s : Finset ι)
    (K : ℝ) (π₁ π₂ π₃ π₄ : α → W) (c : ι → ℝ) (φ : ι → W → ℝ) :
    K * (∑ x ∈ X, (∑ t ∈ s, c t * φ t (π₁ x)) * (∑ t ∈ s, c t * φ t (π₂ x)) *
        (∑ t ∈ s, c t * φ t (π₃ x)) * (∑ t ∈ s, c t * φ t (π₄ x))) =
      ∑ τ ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), (c τ.1.1 * c τ.1.2 * c τ.2.1 * c τ.2.2) *
        (K * ∑ x ∈ X, φ τ.1.1 (π₁ x) * φ τ.1.2 (π₂ x) * φ τ.2.1 (π₃ x) * φ τ.2.2 (π₄ x)) := by
  have h2 (u v : ι → ℝ) : (∑ a ∈ s, u a) * (∑ b ∈ s, v b) = ∑ p ∈ s ×ˢ s, u p.1 * v p.2 := by
    rw [sum_product, sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  have hexp (x : α) : (∑ t ∈ s, c t * φ t (π₁ x)) * (∑ t ∈ s, c t * φ t (π₂ x)) *
      (∑ t ∈ s, c t * φ t (π₃ x)) * (∑ t ∈ s, c t * φ t (π₄ x)) =
      ∑ τ ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), (c τ.1.1 * c τ.1.2 * c τ.2.1 * c τ.2.2) *
        (φ τ.1.1 (π₁ x) * φ τ.1.2 (π₂ x) * φ τ.2.1 (π₃ x) * φ τ.2.2 (π₄ x)) := by
    rw [mul_assoc (_ * _), h2, h2, sum_mul]; symm; rw [sum_product]
    refine sum_congr rfl fun _ _ ↦ ?_; symm; rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by dsimp; ring
  simp_rw [hexp]; rw [sum_comm, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum, mul_left_comm]

section RegHelpers
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ}

private theorem abs_rectGraphAvg_sub_le_of_add_self
    (hG₁ : IsNdlGraph G₁ n₁ d₁ lam₁) (hG₂ : IsNdlGraph G₂ n₂ d₂ lam₂) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {g h : V₁ × V₂ → ℝ} (hg : ∀ p, |g p| ≤ 1) (hh : ∀ p, |h p| ≤ 1)
    {η : ℝ} (hη : boxNorm2D h ≤ η) :
    |rectGraphAvg G₁ d₁ G₂ d₂ (g + h) (g + h) (g + h) (g + h) -
        rectGraphAvg G₁ d₁ G₂ d₂ g g g g| ≤
      15 * η + 45 * (max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))) ^ (1 / 4 : ℝ) := by
  classical
  let ω₀ : Fin 4 → Bool := fun _ ↦ true
  have hsub : rectGraphAvg G₁ d₁ G₂ d₂ (g + h) (g + h) (g + h) (g + h) -
      rectGraphAvg G₁ d₁ G₂ d₂ g g g g = ∑ ω ∈ (univ : Finset (Fin 4 → Bool)).erase ω₀,
        rectGraphAvg G₁ d₁ G₂ d₂ (if ω 0 then g else h) (if ω 1 then g else h)
          (if ω 2 then g else h) (if ω 3 then g else h) := by
    rw [rectGraphAvg_add_self, ← add_sum_erase univ _ (mem_univ ω₀)]; simp [ω₀]
  have hcard : #((univ : Finset (Fin 4 → Bool)).erase ω₀) = 15 := by
    rw [card_erase_of_mem (mem_univ ω₀), card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]; norm_num
  have hslot (b : Bool) (p : V₁ × V₂) : |(if b then g else h) p| ≤ 1 := by
    cases b <;> [exact hh p; exact hg p]
  have ht (b : Bool) (hb : η < boxNorm2D (if b then g else h)) : b = true := by
    cases b <;> [exact absurd hb (not_lt.mpr hη); rfl]
  have hterm (ω : Fin 4 → Bool) (hω : ω ∈ (univ : Finset (Fin 4 → Bool)).erase ω₀) :
      |rectGraphAvg G₁ d₁ G₂ d₂ (if ω 0 then g else h) (if ω 1 then g else h)
        (if ω 2 then g else h) (if ω 3 then g else h)| ≤
      η + 3 * (max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))) ^ (1 / 4 : ℝ) := by
    have hmin : min (min (boxNorm2D (if ω 0 then g else h)) (boxNorm2D (if ω 1 then g else h)))
        (min (boxNorm2D (if ω 2 then g else h)) (boxNorm2D (if ω 3 then g else h))) ≤ η := by
      by_contra! hlt; simp only [lt_min_iff] at hlt
      refine (mem_erase.mp hω).1 (funext fun j ↦ ?_)
      fin_cases j <;> first
        | exact ht _ hlt.1.1 | exact ht _ hlt.1.2 | exact ht _ hlt.2.1 | exact ht _ hlt.2.2
    exact (hG₁.abs_rectGraphAvg_le_min_boxNorm2D hG₂ hd₁ hd₂
      (hslot (ω 0)) (hslot (ω 1)) (hslot (ω 2)) (hslot (ω 3))).trans (by linarith)
  rw [hsub]; exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq
    (by rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]; ring))

private theorem abs_rectGraphAvg_finiteCondExp_sub_le
    (hG₁ : IsNdlGraph G₁ n₁ d₁ lam₁) (hG₂ : IsNdlGraph G₂ n₂ d₂ lam₂) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (B : MeasurableSpace V₁) (C : MeasurableSpace V₂) {k : ℕ}
    (hkB : sigmaAlgebraComplexity B ≤ k) (hkC : sigmaAlgebraComplexity C ≤ k)
    {f : V₁ × V₂ → ℝ} (hf : ∀ p, f p ∈ Set.Icc 0 1) :
    let g := finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C) f
    |rectGraphAvg G₁ d₁ G₂ d₂ g g g g - rectUniformAvg g g g g| ≤
      3 * (2 : ℝ) ^ (8 * k) * max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ)) := by
  classical
  intro g; let 𝒜 : Finset (Finset V₁ × Finset V₂) := measurableAtomSet B ×ˢ measurableAtomSet C
  let 𝒬 := (𝒜 ×ˢ 𝒜) ×ˢ (𝒜 ×ˢ 𝒜)
  let c : Finset V₁ × Finset V₂ → ℝ := fun t ↦ ((#t.1 : ℝ) * (#t.2 : ℝ))⁻¹ * ∑ q ∈ t.1 ×ˢ t.2, f q
  let φ : Finset V₁ × Finset V₂ → V₁ × V₂ → ℝ := fun t ↦ prodInd t.1 t.2
  have hg_eq : g = fun p ↦ ∑ t ∈ 𝒜, c t * φ t p := funext fun p ↦ by
    simpa only [g, 𝒜, c, φ, prodInd, sum_product] using
      finiteCondExp_prod_eq_sum_measurableAtomSet B C f p
  have hc_abs (t : Finset V₁ × Finset V₂) : |c t| ≤ 1 := by
    change |((#t.1 : ℝ) * (#t.2 : ℝ))⁻¹ * ∑ q ∈ t.1 ×ˢ t.2, f q| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg fun q _ ↦ (hf q).1))]
    by_cases h0 : (#t.1 : ℝ) * (#t.2 : ℝ) = 0
    · rw [h0, inv_zero, zero_mul]; exact zero_le_one
    · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0)), mul_one]
      exact (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun q _ ↦ (hf q).2).trans_eq
        (by simp [card_product, Nat.cast_mul])
  have hN_lin : rectGraphAvg G₁ d₁ G₂ d₂ g g g g = ∑ τ ∈ 𝒬,
      (c τ.1.1 * c τ.1.2 * c τ.2.1 * c τ.2.2) *
        rectGraphAvg G₁ d₁ G₂ d₂ (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2) := by
    rw [hg_eq, rectGraphAvg_def, ← sum_product']
    exact (quad_sum_linear_comb
      (G₁.toDigraph.interedges univ univ ×ˢ G₂.toDigraph.interedges univ univ) 𝒜 _
      (fun q ↦ (q.1.1, q.2.1)) (fun q ↦ (q.1.1, q.2.2)) (fun q ↦ (q.1.2, q.2.1))
      (fun q ↦ (q.1.2, q.2.2)) c φ).trans <| sum_congr rfl fun _ _ ↦ by
        rw [rectGraphAvg_def, ← sum_product']
  have hM_lin : rectUniformAvg g g g g = ∑ τ ∈ 𝒬, (c τ.1.1 * c τ.1.2 * c τ.2.1 * c τ.2.2) *
      rectUniformAvg (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2) := by
    have hprod4 (ψ : V₁ → V₁ → V₂ → V₂ → ℝ) :
        (∑ a : V₁, ∑ b : V₁, ∑ c' : V₂, ∑ d : V₂, ψ a b c' d) =
          ∑ q ∈ (univ : Finset ((V₁ × V₁) × (V₂ × V₂))), ψ q.1.1 q.1.2 q.2.1 q.2.2 := by
      simp_rw [Fintype.sum_prod_type]
    rw [hg_eq, rectUniformAvg_def, hprod4]
    exact (quad_sum_linear_comb (univ : Finset ((V₁ × V₁) × (V₂ × V₂))) 𝒜 _
      (fun q ↦ (q.1.1, q.2.1)) (fun q ↦ (q.1.1, q.2.2)) (fun q ↦ (q.1.2, q.2.1))
      (fun q ↦ (q.1.2, q.2.2)) c φ).trans <| sum_congr rfl fun _ _ ↦ by
        rw [rectUniformAvg_def, hprod4]
  let E := 3 * max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))
  have hE0 : 0 ≤ E := mul_nonneg (by positivity)
    (le_max_of_le_left (div_nonneg hG₁.lam_nonneg (Nat.cast_nonneg d₁)))
  have hpt (τ) (_ : τ ∈ 𝒬) : |(c τ.1.1 * c τ.1.2 * c τ.2.1 * c τ.2.2) *
      (rectGraphAvg G₁ d₁ G₂ d₂ (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2) -
        rectUniformAvg (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2))| ≤ E := by
    have hc4 := abs_mul_le_one (abs_mul_le_one (hc_abs τ.1.1) (hc_abs τ.1.2))
      (abs_mul_le_one (hc_abs τ.2.1) (hc_abs τ.2.2))
    have hind : |rectGraphAvg G₁ d₁ G₂ d₂ (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2) -
        rectUniformAvg (φ τ.1.1) (φ τ.1.2) (φ τ.2.1) (φ τ.2.2)| ≤ E := by
      dsimp only [φ, E]; rw [rectGraphAvg_indicator_prod, rectUniformAvg_indicator_prod,
        mul_assoc (univExpect _ * univExpect _)]
      exact abs_mul_sub_mul_le
        (abs_edgeCount_div_sub_univExpect_le hG₁ hd₁ _ _)
        (abs_edgeCount_div_sub_univExpect_le hG₂ hd₂ _ _)
        (abs_mul_le_one (abs_univExpect_indicator_le_one _) (abs_univExpect_indicator_le_one _))
        (abs_mul_le_one (abs_univExpect_indicator_le_one _) (abs_univExpect_indicator_le_one _))
        ((div_le_one (Nat.cast_pos.mpr hd₂)).mpr (min_le_right _ _))
        ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (le_max_left _ _))
        ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (le_max_right _ _))
    rw [abs_mul, mul_assoc (c τ.1.1 * c τ.1.2)]
    exact (mul_le_mul hc4 hind (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
  have hcard_A : #𝒜 ≤ 2 ^ (2 * k) := (card_product _ _).trans_le <| (Nat.mul_le_mul
    ((card_measurableAtomSet_le_two_pow_sigmaAlgebraComplexity B).trans
      (Nat.pow_le_pow_right (by decide) hkB))
    ((card_measurableAtomSet_le_two_pow_sigmaAlgebraComplexity C).trans
      (Nat.pow_le_pow_right (by decide) hkC))).trans_eq (by rw [← pow_add, two_mul])
  have hle_A : (#𝒜 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hcard_A
  have hcard_Q : (#𝒬 : ℝ) ≤ (2 : ℝ) ^ (8 * k) := by
    rw [show (#𝒬 : ℝ) = (#𝒜 : ℝ) ^ 4 by dsimp [𝒬]; simp [card_product]; ring]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle_A 4).trans_eq
      (by rw [← pow_mul, show 2 * k * 4 = 8 * k by ring])
  rw [hN_lin, hM_lin, ← sum_sub_distrib]; simp_rw [← mul_sub]
  exact ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans_eq
    (by rw [sum_const, nsmul_eq_mul]))).trans
    ((mul_le_mul_of_nonneg_right hcard_Q hE0).trans_eq (by dsimp [E]; ring))

end RegHelpers

/-- Cartesian product rectangle counting theorem: for any `0 < δ' < δ < 1`, there exists `ε > 0`
(depending only on `δ'` and `δ`) such that for any `(nᵢ, dᵢ, λᵢ)`-graphs `G₁, G₂` with `0 < dᵢ`
and `max (λ₁ / d₁) (λ₂ / d₂) < ε`, every subset `S ⊆ V₁ × V₂` of density at least `δ` satisfies
`δ' ^ 4 * n₁ * n₂ * d₁ * d₂ < rectEdgeCount G₁ G₂ S`. -/
theorem exists_eps_lt_rectEdgeCount_of_max_div_lt {δ' δ : ℝ}
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδ : δ < 1) :
    ∃ ε > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
      {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ},
      IsNdlGraph G₁ n₁ d₁ lam₁ → IsNdlGraph G₂ n₂ d₂ lam₂ → 0 < d₁ → 0 < d₂ →
      max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ)) < ε →
      ∀ S : Finset (V₁ × V₂), δ * (Fintype.card (V₁ × V₂) : ℝ) ≤ (#S : ℝ) →
        δ' ^ 4 * (n₁ : ℝ) * (n₂ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) <
          (rectEdgeCount G₁ G₂ S : ℝ) := by
  have hgap : 0 < δ ^ 4 - δ' ^ 4 := sub_pos.mpr (pow_lt_pow_left₀ hδ'δ hδ'.le (by decide : 4 ≠ 0))
  let gap := δ ^ 4 - δ' ^ 4; let η := gap / 60; have hη : 0 < η := div_pos hgap (by positivity)
  let K : ℝ := 3 * (2 : ℝ) ^ (8 * ⌊η⁻¹ ^ 8⌋₊); have hK : 0 < K := by positivity
  let ε : ℝ := min (gap / (4 * K)) ((gap / 180) ^ 4)
  refine ⟨ε, lt_min (div_pos hgap (by positivity)) (pow_pos (div_pos hgap (by positivity)) 4), ?_⟩
  intro V₁ V₂ _ _ _ _ G₁ G₂ n₁ d₁ n₂ d₂ lam₁ lam₂ hG₁ hG₂ hd₁ hd₂ hM_lt S hS
  let M : ℝ := max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ))
  have hM0 : 0 ≤ M := le_max_of_le_left (div_nonneg hG₁.lam_nonneg (Nat.cast_nonneg d₁))
  let fS : V₁ × V₂ → ℝ := (S : Set (V₁ × V₂)).indicator 1
  have hfS_Icc (p : V₁ × V₂) : fS p ∈ Set.Icc 0 1 := by by_cases hp : p ∈ S <;> simp [fS, hp]
  obtain ⟨B, C, _, _, -, -, -, -, hcB, hcC, hbox⟩ :=
    exists_measurableSpace_boxNorm2D_sub_finiteCondExp_le S hη
  let g := finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C) fS; let h := fS - g
  have hg_Icc (p : V₁ × V₂) : g p ∈ Set.Icc 0 1 :=
    finiteCondExp_mem_Icc_of_mem_Icc (@Prod.instMeasurableSpace V₁ V₂ B C) hfS_Icc p
  have hg_abs (p : V₁ × V₂) : |g p| ≤ 1 := abs_le.mpr ⟨by linarith [(hg_Icc p).1], (hg_Icc p).2⟩
  have hh_abs (p : V₁ × V₂) : |h p| ≤ 1 := abs_le.mpr
    ⟨by dsimp [h]; linarith [(hfS_Icc p).1, (hg_Icc p).2],
      by dsimp [h]; linarith [(hfS_Icc p).2, (hg_Icc p).1]⟩
  have hNSg : |rectGraphAvg G₁ d₁ G₂ d₂ fS fS fS fS - rectGraphAvg G₁ d₁ G₂ d₂ g g g g| ≤
      15 * η + 45 * M ^ (1 / 4 : ℝ) := by
    rw [show fS = g + h from funext fun p ↦ by simp [h]]
    exact abs_rectGraphAvg_sub_le_of_add_self hG₁ hG₂ hd₁ hd₂ hg_abs hh_abs hbox
  have hMSg : |rectUniformAvg fS fS fS fS - rectUniformAvg g g g g| ≤ 15 * η :=
    (abs_rectUniformAvg_sub_le_of_mem_Icc_zero_one hfS_Icc hg_Icc).trans
      (mul_le_mul_of_nonneg_left hbox (by positivity))
  have hNMg : |rectGraphAvg G₁ d₁ G₂ d₂ g g g g - rectUniformAvg g g g g| ≤ K * M :=
    abs_rectGraphAvg_finiteCondExp_sub_le hG₁ hG₂ hd₁ hd₂ B C hcB hcC hfS_Icc
  have hδ_le_div : δ ≤ (#S : ℝ) / ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) := by
    rw [← Nat.cast_mul, ← Fintype.card_prod, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact hS
  have hM_fS : δ ^ 4 ≤ rectUniformAvg fS fS fS fS :=
    (pow_le_pow_left₀ (by linarith) hδ_le_div 4).trans
      (pow_four_card_div_le_rectUniformAvg_indicator S)
  have hKM_lt : K * M < gap / 4 := (mul_lt_mul_of_pos_left (hM_lt.trans_le (min_le_left _ _))
    hK).trans_eq (by field_simp [hK.ne'])
  have hM4_lt : 45 * M ^ (1 / 4 : ℝ) < gap / 4 := by
    have hrpow : M ^ (1 / 4 : ℝ) < gap / 180 := (Real.rpow_lt_rpow hM0
      (hM_lt.trans_le (min_le_right _ _)) (by positivity : (0 : ℝ) < 1 / 4)).trans_eq <| by
        rw [← Real.rpow_natCast (gap / 180), ← Real.rpow_mul (by positivity : 0 ≤ gap / 180)]
        norm_num
    linarith
  have hN_gt : δ' ^ 4 < rectGraphAvg G₁ d₁ G₂ d₂ fS fS fS fS := by
    have hη_eq : 30 * η = gap / 2 := by dsimp [η]; ring
    dsimp [gap] at hη_eq hKM_lt hM4_lt
    linarith [(abs_le.mp hNSg).1, (abs_le.mp hMSg).2, (abs_le.mp hNMg).1]
  rw [rectGraphAvg_indicator_eq hG₁.card_eq hG₂.card_eq S] at hN_gt
  have hdenom_pos : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by
    rw [← hG₁.card_eq, ← hG₂.card_eq]
    exact mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)) (Nat.cast_pos.mpr hd₁)) (Nat.cast_pos.mpr hd₂)
  exact ((lt_div_iff₀ hdenom_pos).mp hN_gt).trans_eq' (by ring)

/-- Four-cycle corollary in `G₁ □ G₂`: for any `0 < δ < 1`, there exists `ε > 0` depending only on
`δ` such that whenever `G₁, G₂` are `(nᵢ, dᵢ, λᵢ)`-graphs with `0 < dᵢ` and
`max (λ₁ / d₁) (λ₂ / d₂) < ε`, every subset `S ⊆ V₁ × V₂` of density at least `δ` contains four
pairwise distinct vertices forming a 4-cycle in `G₁ □ G₂` with `G₁.Adj u₁ u₂` and
`G₂.Adj v₁ v₂`. -/
theorem exists_boxProd_four_cycle_in_subset {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ ε > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
      {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ},
      IsNdlGraph G₁ n₁ d₁ lam₁ → IsNdlGraph G₂ n₂ d₂ lam₂ → 0 < d₁ → 0 < d₂ →
      max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ)) < ε →
      ∀ S : Finset (V₁ × V₂), δ * (Fintype.card (V₁ × V₂) : ℝ) ≤ (#S : ℝ) →
        ∃ (u₁ u₂ : V₁) (v₁ v₂ : V₂), G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂ ∧
          [(u₁, v₁), (u₁, v₂), (u₂, v₂), (u₂, v₁)].Nodup ∧
          (u₁, v₁) ∈ S ∧ (u₁, v₂) ∈ S ∧ (u₂, v₂) ∈ S ∧ (u₂, v₁) ∈ S ∧
          (G₁ □ G₂).Adj (u₁, v₁) (u₁, v₂) ∧ (G₁ □ G₂).Adj (u₁, v₂) (u₂, v₂) ∧
          (G₁ □ G₂).Adj (u₂, v₂) (u₂, v₁) ∧ (G₁ □ G₂).Adj (u₂, v₁) (u₁, v₁) := by
  obtain ⟨ε, hε, hthm⟩ := exists_eps_lt_rectEdgeCount_of_max_div_lt (δ' := δ / 2)
    (by positivity) (by linarith) hδ₁
  refine ⟨ε, hε, ?_⟩; intro V₁ V₂ _ _ _ _ G₁ G₂ n₁ d₁ n₂ d₂ lam₁ lam₂ hG₁ hG₂ hd₁ hd₂ hM S hS
  classical
  have hpos : 0 < rectEdgeCount G₁ G₂ S := Nat.cast_pos.mp
    ((by positivity : (0 : ℝ) ≤ _).trans_lt (hthm hG₁ hG₂ hd₁ hd₂ hM S hS))
  rw [rectEdgeCount_def] at hpos; obtain ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hmem⟩ := card_pos.mp hpos
  rcases mem_filter.mp hmem with ⟨hprod, hs₁, hs₂, hs₃, hs₄⟩
  rcases mem_product.mp hprod with ⟨he₁, he₂⟩
  have hu := (Digraph.mem_interedges_iff.mp he₁).2.2
  have hv := (Digraph.mem_interedges_iff.mp he₂).2.2
  rcases boxProd_adj_four_corners hu hv with ⟨hnodup, ha₁, ha₂, ha₃, ha₄⟩
  exact ⟨u₁, u₂, v₁, v₂, hu, hv, hnodup, hs₁, hs₂, hs₄, hs₃, ha₁, ha₂, ha₃, ha₄⟩

/-- Intended-domain joint non-vacuity witness on Paley graphs: for any `0 < δ' < δ < 1`, there
exists `ε > 0` satisfying the universal Cartesian-product rectangle threshold together with a
prime `p` (`p % 4 = 1`) and a proper subset `S ≠ Finset.univ` of `ZMod p × ZMod p` on which
`G = paleyGraph (ZMod p) hF` satisfies all hypotheses and achieves the rectangle lower bound. -/
theorem exists_paleyGraph_zmod_rectEdgeCount_witness {δ' δ : ℝ}
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδ : δ < 1) :
    ∃ ε > 0, (∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
        {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n₁ d₁ n₂ d₂ : ℕ} {lam₁ lam₂ : ℝ},
        IsNdlGraph G₁ n₁ d₁ lam₁ → IsNdlGraph G₂ n₂ d₂ lam₂ → 0 < d₁ → 0 < d₂ →
        max (lam₁ / (d₁ : ℝ)) (lam₂ / (d₂ : ℝ)) < ε →
        ∀ S : Finset (V₁ × V₂), δ * (Fintype.card (V₁ × V₂) : ℝ) ≤ (#S : ℝ) →
          δ' ^ 4 * (n₁ : ℝ) * (n₂ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) < (rectEdgeCount G₁ G₂ S : ℝ)) ∧
      ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
        ∃ (hF : Fintype.card (ZMod p) % 4 = 1) (S : Finset (ZMod p × ZMod p)),
          let G := paleyGraph (ZMod p) hF
          IsNdlGraph G p ((p - 1) / 2) ((Real.sqrt p + 1) / 2) ∧ 0 < (p - 1) / 2 ∧
          ((Real.sqrt p + 1) / 2) / (((p - 1) / 2 : ℕ) : ℝ) < ε ∧
          δ * (Fintype.card (ZMod p × ZMod p) : ℝ) ≤ (#S : ℝ) ∧ S ≠ Finset.univ ∧
          δ' ^ 4 * (p : ℝ) ^ 2 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2 < (rectEdgeCount G G S : ℝ) := by
  obtain ⟨ε, hε, hthm⟩ := exists_eps_lt_rectEdgeCount_of_max_div_lt.{0, 0} hδ' hδ'δ hδ
  refine ⟨ε, hε, hthm, ?_⟩; let N : ℕ := max 5 (max ⌈(1 / ε + 1) ^ 2⌉₊ ⌈(1 - δ)⁻¹⌉₊)
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q := 4) (a := 1) (by decide) (by decide)
  have hp5 : 5 < p := (le_max_left 5 _).trans_lt hpN
  have hp_sq : (1 / ε + 1) ^ 2 < (p : ℝ) := (Nat.le_ceil _).trans_lt
    (Nat.cast_lt.mpr (((le_max_left _ _).trans (le_max_right 5 _)).trans_lt hpN))
  have hp_inv : (1 - δ)⁻¹ ≤ (p : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right 5 _)).trans hpN.le))
  have hp_mod : p % 4 = 1 := by rw [Nat.ModEq] at hmod; simpa using hmod
  refine ⟨p, hp, ?_⟩; let _ : Fact p.Prime := ⟨hp⟩
  have hF : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp_mod
  let S : Finset (ZMod p × ZMod p) := univ.erase (0, 0); let G := paleyGraph (ZMod p) hF
  have hG : IsNdlGraph G p ((p - 1) / 2) ((Real.sqrt p + 1) / 2) := by
    have h := isNdlGraph_paleyGraph hF; rwa [ZMod.card] at h
  have hd_pos : 0 < (p - 1) / 2 := by omega
  have hd_cast : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.pos, Nat.cast_one] at h1; linarith
  have hsqrt_gt : 1 / ε + 1 < Real.sqrt p := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg p)
    (hp_sq.trans_eq (Real.sq_sqrt (Nat.cast_nonneg p)).symm)
  have hratio : ((Real.sqrt p + 1) / 2) / (((p - 1) / 2 : ℕ) : ℝ) < ε := by
    rw [hd_cast]; have hsub_pos : 0 < Real.sqrt p - 1 := by linarith [div_pos one_pos hε]
    have hadd_pos : 0 < Real.sqrt p + 1 := by positivity
    rw [show ((Real.sqrt p + 1) / 2) / (((p : ℝ) - 1) / 2) = 1 / (Real.sqrt p - 1) by
        rw [show (p : ℝ) - 1 = (Real.sqrt p - 1) * (Real.sqrt p + 1) by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg p)]]
        field_simp [hsub_pos.ne', hadd_pos.ne'], div_lt_iff₀ hsub_pos]
    linarith [(div_lt_iff₀ hε).mp (show 1 / ε < Real.sqrt p - 1 by linarith)]
  have hS_ne : S ≠ Finset.univ := fun heq ↦
    absurd (heq ▸ mem_univ ((0, 0) : ZMod p × ZMod p)) (notMem_erase (0, 0) univ)
  have hS_dens : δ * (Fintype.card (ZMod p × ZMod p) : ℝ) ≤ (#S : ℝ) := by
    have hcp : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
    rw [hcp, Nat.cast_pow, show #S = p ^ 2 - 1 by
      dsimp only [S]; rw [card_erase_of_mem (mem_univ _), card_univ, hcp],
      Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_pow, Nat.cast_one]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    nlinarith [(inv_le_iff_one_le_mul₀' (sub_pos.mpr hδ)).mp hp_inv, sub_pos.mpr hδ]
  exact ⟨hF, S, hG, hd_pos, hratio, hS_dens, hS_ne,
    (hthm hG hG hd_pos hd_pos (max_lt hratio hratio) S hS_dens).trans_eq' (by ring)⟩

end Papers.arxiv_2208_04399
