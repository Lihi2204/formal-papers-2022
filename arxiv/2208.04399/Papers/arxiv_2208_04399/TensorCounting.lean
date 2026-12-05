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

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Papers.arxiv_2208_04399.ExpanderMixing
public import Papers.arxiv_2208_04399.PaleyColored

/-!
# Tensor Edge Bilinear Forms and Cycle Counting Lemmas

This module defines under standard Lean axioms the unnormalized `L¹` norm `univL1Norm`, row and
column marginals `rowSum` and `colSum`, and the tensor-product edge bilinear form
`tensorEdgeBilin` on `G.tensorProd G`, proving both the coarse `(d * λ)` tensor counting bound
and the sharp four-subspace marginal counting bound for
`(n, d, λ)`-graphs together with a `paleyGraph (ZMod 17)` witness for the denominator discrepancy
(`n²` vs `n`) in .

## Main declarations

* `Papers.arxiv_2208_04399.univL1Norm` (`univL1Norm_def`, `univL1Norm_nonneg`,
  `univL1Norm_of_nonneg`, `univL1Norm_zero`, `univL1Norm_indicator`), `rowSum` (`rowSum_def`,
  `rowSum_apply`), `colSum` (`colSum_def`, `colSum_apply`): `L¹` norm and marginals.
* `Papers.arxiv_2208_04399.tensorEdgeBilin` (`tensorEdgeBilin_def`, `tensorEdgeBilin_eq_sum_adj`,
  `tensorEdgeBilin_eq_inner_adjMatrix`): tensor-product edge bilinear form on `G.tensorProd G`.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_tensorEdgeBilin_sub_sum_le`,
  `IsNdlGraph.abs_tensorEdgeBilin_sub_le`, `IsNdlGraph.abs_tensorEdgeBilin_sub_le_weak`:
  sharp four-subspace and coarse `(d * λ)` bounds.
* `Papers.arxiv_2208_04399.paleyGraph_zmod_17_tensorEdgeBilin_div_sq_counterexample`:
  concrete `ZMod 17` Paley graph witness for the `d * λ / n²` denominator discrepancy.

## Source correspondence

* `main.tex` (`arXiv:2208.04399`, Section 3.1, lines 433–544):
  lines 443–465 (`SimpleGraph.tensorProd`, `univL1Norm`, `rowSum`, `colSum`, `tensorEdgeBilin`),
   (`IsNdlGraph.abs_tensorEdgeBilin_sub_le_weak`), and
  (`IsNdlGraph.abs_tensorEdgeBilin_sub_sum_le`, `IsNdlGraph.abs_tensorEdgeBilin_sub_le`).

## Formalization Notes

In `main.tex` (`arXiv:2208.04399`), line 453
and lines 538 and 542 write `d * λ / n ^ 2` instead of `d * λ / n` on the marginal term: on lines
534–538, taking square roots of `(1 / n) * ‖G'‖₂²` and `(1 / n) * ‖F'‖₂²` yields `(1 / √n)² = 1 / n`
rather than `1 / n²`. `paleyGraph_zmod_17_tensorEdgeBilin_div_sq_counterexample` exhibits a
nonnegative function on `FiniteField.paleyGraph (ZMod 17)` violating the `d * λ / n ^ 2` bound while
satisfying `IsNdlGraph.abs_tensorEdgeBilin_sub_le`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField
open scoped Matrix RealInnerProductSpace

/-! ### 1. Unnormalized `L¹` Norm, Marginals, and Tensor Edge Bilinear Form -/

/-- Unnormalized `L¹` norm `∑ w : W, |f w|` of a real-valued function on a finite type `W`. -/
noncomputable def univL1Norm {W : Type*} [Fintype W] (f : W → ℝ) : ℝ := ∑ w : W, |f w|

/-- Definitional expansion of `univL1Norm`. -/
theorem univL1Norm_def {W : Type*} [Fintype W] (f : W → ℝ) : univL1Norm f = ∑ w : W, |f w| := by
  rfl

/-- Nonnegativity of `univL1Norm`. -/
theorem univL1Norm_nonneg {W : Type*} [Fintype W] (f : W → ℝ) : 0 ≤ univL1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For a pointwise nonnegative function `f : W → ℝ`, `univL1Norm f` equals `∑ w : W, f w`. -/
theorem univL1Norm_of_nonneg {W : Type*} [Fintype W] {f : W → ℝ} (hf : ∀ w : W, 0 ≤ f w) :
    univL1Norm f = ∑ w : W, f w := Finset.sum_congr rfl fun w _ ↦ abs_of_nonneg (hf w)

/-- Unnormalized `L¹` norm of the zero function is `0`. -/
@[simp, grind =]
theorem univL1Norm_zero {W : Type*} [Fintype W] : univL1Norm (0 : W → ℝ) = 0 := by
  simp [univL1Norm_def]

/-- Unnormalized `L¹` norm of the `{0, 1}`-indicator of `A : Finset W` equals `#A`. -/
@[simp, grind =]
theorem univL1Norm_indicator {W : Type*} [Fintype W] (A : Finset W) :
    univL1Norm ((A : Set W).indicator (1 : W → ℝ)) = (#A : ℝ) := by
  classical
  have hite : ∀ w : W, |(A : Set W).indicator (1 : W → ℝ) w| = if w ∈ A then 1 else 0 :=
    fun w ↦ by by_cases hw : w ∈ A <;> simp [hw]
  simp [univL1Norm_def, hite]

/-- Row marginal `F(x) = ∑ y : V₂, f (x, y)` of a function `f : V₁ × V₂ → ℝ`. -/
noncomputable def rowSum {V₁ V₂ : Type*} [Fintype V₂] (f : V₁ × V₂ → ℝ) (x : V₁) : ℝ :=
  ∑ y : V₂, f (x, y)

/-- Unapplied definitional expansion of `rowSum`. -/
theorem rowSum_def {V₁ V₂ : Type*} [Fintype V₂] (f : V₁ × V₂ → ℝ) :
    rowSum f = fun x : V₁ ↦ ∑ y : V₂, f (x, y) := by rfl

/-- Pointwise evaluation of `rowSum`. -/
@[simp, grind =]
theorem rowSum_apply {V₁ V₂ : Type*} [Fintype V₂] (f : V₁ × V₂ → ℝ) (x : V₁) :
    rowSum f x = ∑ y : V₂, f (x, y) := by rfl

/-- Column marginal `F'(y) = ∑ x : V₁, f (x, y)` of a function `f : V₁ × V₂ → ℝ`. -/
noncomputable def colSum {V₁ V₂ : Type*} [Fintype V₁] (f : V₁ × V₂ → ℝ) (y : V₂) : ℝ :=
  ∑ x : V₁, f (x, y)

/-- Unapplied definitional expansion of `colSum`. -/
theorem colSum_def {V₁ V₂ : Type*} [Fintype V₁] (f : V₁ × V₂ → ℝ) :
    colSum f = fun y : V₂ ↦ ∑ x : V₁, f (x, y) := by rfl

/-- Pointwise evaluation of `colSum`. -/
@[simp, grind =]
theorem colSum_apply {V₁ V₂ : Type*} [Fintype V₁] (f : V₁ × V₂ → ℝ) (y : V₂) :
    colSum f y = ∑ x : V₁, f (x, y) := by rfl

/-- Tensor-product edge bilinear form of `G` on `f, g : V × V → ℝ`, summing `f (x, y) * g (z, w)`
over all directed arcs `((x, y), (z, w))` of `(G.tensorProd G).toDigraph`. -/
noncomputable def tensorEdgeBilin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f g : V × V → ℝ) : ℝ :=
  ∑ q ∈ (G.tensorProd G).toDigraph.interedges univ univ, f q.1 * g q.2

/-- Definitional expansion of `tensorEdgeBilin`. -/
theorem tensorEdgeBilin_def {V : Type*} [Fintype V] (G : SimpleGraph V) (f g : V × V → ℝ) :
    tensorEdgeBilin G f g =
      ∑ q ∈ (G.tensorProd G).toDigraph.interedges univ univ, f q.1 * g q.2 := by rfl

/-- Expansion of `tensorEdgeBilin G f g` as a quadruple vertex sum over pairs of edges `G.Adj x z`
and `G.Adj y w`. -/
theorem tensorEdgeBilin_eq_sum_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V × V → ℝ) :
    tensorEdgeBilin G f g = ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V,
        if G.Adj x z ∧ G.Adj y w then f (x, y) * g (z, w) else 0 := by
  have hinter : (G.tensorProd G).toDigraph.interedges univ univ =
      (univ ×ˢ univ).filter
        fun q : (V × V) × (V × V) ↦ G.Adj q.1.1 q.2.1 ∧ G.Adj q.1.2 q.2.2 := by
    ext ⟨⟨x, y⟩, ⟨z, w⟩⟩; simp [Digraph.mem_interedges_iff]
  rw [tensorEdgeBilin_def, hinter, Finset.sum_filter, Finset.sum_product]
  simp_rw [Fintype.sum_prod_type]

/-- Bilinear adjacency-matrix representation `tensorEdgeBilin G f g = ⟨f, (A ⊗ A) g⟩` via the
adjacency matrix of `G.tensorProd G`. -/
theorem tensorEdgeBilin_eq_inner_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V × V → ℝ) :
    tensorEdgeBilin G f g = ∑ p : V × V, f p * (((G.tensorProd G).adjMatrix ℝ) *ᵥ g) p := by
  have hinter : (G.tensorProd G).toDigraph.interedges univ univ =
      (univ ×ˢ univ).filter fun q : (V × V) × (V × V) ↦ (G.tensorProd G).Adj q.1 q.2 := by
    ext ⟨p, p'⟩; simp [Digraph.mem_interedges_iff]
  rw [tensorEdgeBilin_def, hinter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> ring

/-! ### 2. Centered Tensor Decomposition and Cycle Counting Bounds -/

private lemma abs_sum_mul_le_univL2Norm {W : Type*} [Fintype W] (a b : W → ℝ) :
    |∑ w : W, a w * b w| ≤ univL2Norm a * univL2Norm b :=
  (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (univL2Norm_nonneg a) (univL2Norm_nonneg b))).mp <| by
    rw [sq_abs, mul_pow, univL2Norm_sq, univL2Norm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset W) a b

section TensorHelpers

variable {V : Type*} [Fintype V]

private lemma mulVec_eq_sum (M : Matrix V V ℝ) (v : V → ℝ) (x : V) :
    (M *ᵥ v) x = ∑ z : V, M x z * v z := rfl

private lemma sum_sq_sub_univExpect [Nonempty V] (v : V → ℝ) :
    (∑ _x : V, (univExpect v) ^ 2) + ∑ x : V, (v x - univExpect v) ^ 2 = ∑ x : V, (v x) ^ 2 := by
  have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : ∀ x : V, (v x - univExpect v) ^ 2 =
      (v x) ^ 2 - 2 * univExpect v * v x + (univExpect v) ^ 2 := fun _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ x : V, v x = (Fintype.card V : ℝ) * univExpect v by
    rw [univExpect_def, ← mul_assoc, mul_inv_cancel₀ hm, one_mul],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma sum_sub_univExpect_eq_zero [Nonempty V] (v : V → ℝ) :
    ∑ x : V, (v x - univExpect v) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, univExpect_def,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, sub_self]

private noncomputable def centeredAdj (G : SimpleGraph V) [DecidableRel G.Adj] (n d : ℕ) :
    Matrix V V ℝ := Matrix.of fun u v ↦ G.adjMatrix ℝ u v - (d : ℝ) / (n : ℝ)

private lemma tensorEdgeBilin_sub_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ)
    (f g : V × V → ℝ) :
    tensorEdgeBilin G f g - δ ^ 2 * (∑ p : V × V, f p) * (∑ p : V × V, g p) =
      ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V,
        (G.adjMatrix ℝ x z * G.adjMatrix ℝ y w - δ ^ 2) * f (x, y) * g (z, w) := by
  have hadj : ∀ x y z w : V, (if G.Adj x z ∧ G.Adj y w then f (x, y) * g (z, w) else 0) =
      G.adjMatrix ℝ x z * G.adjMatrix ℝ y w * f (x, y) * g (z, w) := fun _ _ _ _ ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp_all
  have hconst : δ ^ 2 * (∑ p : V × V, f p) * (∑ p : V × V, g p) =
      ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V, δ ^ 2 * f (x, y) * g (z, w) := by
    rw [Fintype.sum_prod_type f, Fintype.sum_prod_type g, mul_assoc]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [tensorEdgeBilin_eq_sum_adj, hconst]; simp_rw [hadj, ← Finset.sum_sub_distrib, sub_mul]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}

private lemma sum_centeredAdj_col [Nonempty V] (hG : IsNdlGraph G n d lam) (w : V) :
    ∑ y : V, centeredAdj G n d y w = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := (hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcard : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hG.card_eq
  simp only [centeredAdj, Matrix.of_apply, Finset.sum_sub_distrib, ← toDigraph_adjMatrix_eq,
    (toDigraph_isRegularOfDegree_iff.mpr hG.isRegularOfDegree).sum_adjMatrix_col ℝ w,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp [hn_ne]; ring

private lemma centeredAdj_mulVec_eq [Nonempty V] (hG : IsNdlGraph G n d lam) (v : V → ℝ) (x : V) :
    (centeredAdj G n d *ᵥ v) x = (G.adjMatrix ℝ *ᵥ fun z ↦ v z - univExpect v) x := by
  have hn_ne : (n : ℝ) ≠ 0 := hG.card_eq ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hG.card_eq
  simp only [centeredAdj, mulVec_eq_sum, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← toDigraph_adjMatrix_eq,
    (toDigraph_isRegularOfDegree_iff.mpr hG.isRegularOfDegree).sum_adjMatrix_row ℝ x,
    univExpect_def, hcard]; field_simp [hn_ne]

private lemma sum_sq_centeredAdj_mulVec_le_sub [Nonempty V] (hG : IsNdlGraph G n d lam)
    (v : V → ℝ) :
    ∑ x : V, ((centeredAdj G n d *ᵥ v) x) ^ 2 ≤ lam ^ 2 * ∑ z : V, (v z - univExpect v) ^ 2 := by
  rcases Digraph.isSpectralExpander_iff_mulVec.mp hG.toDigraph_isSpectralExpander with ⟨-, -, hm⟩
  have h := hm (fun z ↦ v z - univExpect v) (sum_sub_univExpect_eq_zero v)
  rw [toDigraph_adjMatrix_eq] at h; simp_rw [centeredAdj_mulVec_eq hG]
  simpa only [dotProduct, sq] using h

private lemma sum_sq_centeredAdj_mulVec_le [Nonempty V] (hG : IsNdlGraph G n d lam) (v : V → ℝ) :
    ∑ x : V, ((centeredAdj G n d *ᵥ v) x) ^ 2 ≤ lam ^ 2 * ∑ z : V, (v z) ^ 2 :=
  (sum_sq_centeredAdj_mulVec_le_sub hG v).trans <| mul_le_mul_of_nonneg_left (by
    linarith [sum_sq_sub_univExpect v,
      Finset.sum_nonneg (s := (univ : Finset V)) (fun _ _ ↦ sq_nonneg (univExpect v))])
    (sq_nonneg lam)

private lemma abs_sum_centeredAdj_le [Nonempty V] (hG : IsNdlGraph G n d lam) (a b : V → ℝ) :
    |∑ u : V, ∑ v : V, centeredAdj G n d u v * a u * b v| ≤ lam * univL2Norm a * univL2Norm b := by
  have hrew : (∑ u : V, ∑ v : V, centeredAdj G n d u v * a u * b v) =
      ∑ u : V, a u * (centeredAdj G n d *ᵥ b) u := Finset.sum_congr rfl fun u _ ↦ by
    rw [mulVec_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : univL2Norm (centeredAdj G n d *ᵥ b) ≤ lam * univL2Norm b :=
    (sq_le_sq₀ (univL2Norm_nonneg _) (mul_nonneg hG.lam_nonneg (univL2Norm_nonneg b))).mp <| by
      rw [univL2Norm_sq, mul_pow, univL2Norm_sq]; exact sum_sq_centeredAdj_mulVec_le hG b
  rw [hrew]; exact ((abs_sum_mul_le_univL2Norm a _).trans
    (mul_le_mul_of_nonneg_left hnorm (univL2Norm_nonneg a))).trans_eq (by ring)

private lemma sum_sq_adjMatrix_mulVec_le_degree_sq (hreg : G.IsRegularOfDegree d) (u : V → ℝ) :
    ∑ x : V, ((G.adjMatrix ℝ *ᵥ u) x) ^ 2 ≤ (d : ℝ) ^ 2 * ∑ z : V, (u z) ^ 2 := by
  have hregD : G.toDigraph.IsRegularOfDegree d := toDigraph_isRegularOfDegree_iff.mpr hreg
  have hidem : ∀ x z : V, G.adjMatrix ℝ x z * G.adjMatrix ℝ x z = G.adjMatrix ℝ x z :=
    fun _ _ ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
  have hpt : ∀ x : V, ((G.adjMatrix ℝ *ᵥ u) x) ^ 2 ≤
      (d : ℝ) * ∑ z : V, G.adjMatrix ℝ x z * (u z) ^ 2 := fun x ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
      (fun z ↦ G.adjMatrix ℝ x z) (fun z ↦ G.adjMatrix ℝ x z * u z)
    have hlhs : ∑ z : V, G.adjMatrix ℝ x z * (G.adjMatrix ℝ x z * u z) = (G.adjMatrix ℝ *ᵥ u) x :=
      by rw [mulVec_eq_sum]; exact Finset.sum_congr rfl fun z _ ↦ by rw [← mul_assoc, hidem]
    have hrhs₁ : ∑ z : V, (G.adjMatrix ℝ x z) ^ 2 = (d : ℝ) := by
      rw [← hregD.sum_adjMatrix_row ℝ x, toDigraph_adjMatrix_eq]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [sq, hidem]
    have hrhs₂ : ∑ z : V, (G.adjMatrix ℝ x z * u z) ^ 2 = ∑ z : V, G.adjMatrix ℝ x z * (u z) ^ 2 :=
      Finset.sum_congr rfl fun z _ ↦ by rw [mul_pow, sq (G.adjMatrix ℝ x z), hidem]
    rwa [hlhs, hrhs₁, hrhs₂] at hcs
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [← Finset.sum_mul, ← toDigraph_adjMatrix_eq, hregD.sum_adjMatrix_col ℝ z]

end TensorHelpers

/-- **Signed four-subspace tensor counting bound**: for any `(n, d, λ)`-graph `G` on a nonempty
finite vertex type `V` and any real-valued functions `f, g : V × V → ℝ`,
`|tensorEdgeBilin G f g - (d² / n²) * (∑ f) * (∑ g)| ≤ λ² * ‖f‖₂ * ‖g‖₂ +
(d * λ / n) * (‖rowSum f‖₂ * ‖rowSum g‖₂ + ‖colSum f‖₂ * ‖colSum g‖₂)`. -/
theorem IsNdlGraph.abs_tensorEdgeBilin_sub_sum_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (f g : V × V → ℝ) :
    |tensorEdgeBilin G f g -
        ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * (∑ p : V × V, f p) * (∑ p : V × V, g p)| ≤
      lam ^ 2 * univL2Norm f * univL2Norm g + ((d : ℝ) * lam / (n : ℝ)) *
        (univL2Norm (rowSum f) * univL2Norm (rowSum g) +
          univL2Norm (colSum f) * univL2Norm (colSum g)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hδ : 0 ≤ (d : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg d) hn_pos.le
  let B₄ : V × V → ℝ := fun p ↦
    (centeredAdj G n d *ᵥ fun w ↦ (centeredAdj G n d *ᵥ fun z ↦ g (z, w)) p.1) p.2
  have hsplit : tensorEdgeBilin G f g -
      ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * (∑ p : V × V, f p) * (∑ p : V × V, g p) =
      (∑ p : V × V, f p * B₄ p) +
        ((d : ℝ) / (n : ℝ)) * (∑ y : V, ∑ w : V, centeredAdj G n d y w * colSum f y * colSum g w) +
        ((d : ℝ) / (n : ℝ)) *
          (∑ x : V, ∑ z : V, centeredAdj G n d x z * rowSum f x * rowSum g z) := by
    rw [← div_pow, tensorEdgeBilin_sub_eq_sum G ((d : ℝ) / (n : ℝ)) f g]
    have hpt : ∀ x y z w : V,
        (G.adjMatrix ℝ x z * G.adjMatrix ℝ y w - ((d : ℝ) / (n : ℝ)) ^ 2) * f (x, y) * g (z, w) =
          f (x, y) * (centeredAdj G n d y w * (centeredAdj G n d x z * g (z, w))) +
            ((d : ℝ) / (n : ℝ)) * ((centeredAdj G n d y w * f (x, y)) * g (z, w)) +
            ((d : ℝ) / (n : ℝ)) * ((centeredAdj G n d x z * f (x, y)) * g (z, w)) :=
      fun _ _ _ _ ↦ by simp only [centeredAdj, Matrix.of_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib]; congr 1
    · congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [B₄]; simp_rw [mulVec_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      · simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy : ∀ x : V, (∑ z : V, ∑ w : V, (centeredAdj G n d y w * f (x, y)) * g (z, w)) =
            ∑ w : V, f (x, y) * (centeredAdj G n d y w * colSum g w) := fun _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.mul_sum, colSum_apply]; ring
        simp_rw [hy]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ by simp only [← Finset.sum_mul, colSum_apply]; ring
    · simp_rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ ↦ by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, rowSum_apply]
  have hB₄_norm : univL2Norm B₄ ≤ lam ^ 2 * univL2Norm g := by
    refine (sq_le_sq₀ (univL2Norm_nonneg _)
      (mul_nonneg (sq_nonneg lam) (univL2Norm_nonneg g))).mp ?_
    rw [univL2Norm_sq, Fintype.sum_prod_type, mul_pow, univL2Norm_sq, Fintype.sum_prod_type_right]
    dsimp only [B₄]
    calc ∑ x : V, ∑ y : V,
          ((centeredAdj G n d *ᵥ fun w ↦ (centeredAdj G n d *ᵥ fun z ↦ g (z, w)) x) y) ^ 2
        ≤ ∑ x : V, lam ^ 2 * ∑ w : V, ((centeredAdj G n d *ᵥ fun z ↦ g (z, w)) x) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ sum_sq_centeredAdj_mulVec_le hG _
      _ = lam ^ 2 * ∑ w : V, ∑ x : V, ((centeredAdj G n d *ᵥ fun z ↦ g (z, w)) x) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ lam ^ 2 * (lam ^ 2 * ∑ w : V, ∑ z : V, (g (z, w)) ^ 2) := mul_le_mul_of_nonneg_left
          (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
            sum_sq_centeredAdj_mulVec_le hG _) (sq_nonneg lam)
      _ = (lam ^ 2) ^ 2 * ∑ w : V, ∑ z : V, (g (z, w)) ^ 2 := by ring
  have hS₄ : |∑ p : V × V, f p * B₄ p| ≤ lam ^ 2 * univL2Norm f * univL2Norm g :=
    ((abs_sum_mul_le_univL2Norm f B₄).trans
      (mul_le_mul_of_nonneg_left hB₄_norm (univL2Norm_nonneg f))).trans_eq (by ring)
  have hmarg : ∀ a b : V → ℝ, |((d : ℝ) / (n : ℝ)) *
      ∑ u : V, ∑ v : V, centeredAdj G n d u v * a u * b v| ≤
      ((d : ℝ) * lam / (n : ℝ)) * (univL2Norm a * univL2Norm b) := fun a b ↦ by
    rw [abs_mul, abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left (abs_sum_centeredAdj_le hG a b) hδ).trans_eq (by ring)
  rw [hsplit]; linarith [abs_add_three (∑ p : V × V, f p * B₄ p)
    (((d : ℝ) / (n : ℝ)) * ∑ y : V, ∑ w : V, centeredAdj G n d y w * colSum f y * colSum g w)
    (((d : ℝ) / (n : ℝ)) * ∑ x : V, ∑ z : V, centeredAdj G n d x z * rowSum f x * rowSum g z),
    hS₄, hmarg (colSum f) (colSum g), hmarg (rowSum f) (rowSum g)]

/-- **First tensor counting lemma (nonnegative `L¹` form)**: for any `(n, d, λ)`-graph `G` on a
nonempty finite vertex type `V` and any pointwise nonnegative functions `f, g : V × V → ℝ`,
`|tensorEdgeBilin G f g - (d² / n²) * ‖f‖₁ * ‖g‖₁| ≤ λ² * ‖f‖₂ * ‖g‖₂ +
(d * λ / n) * (‖rowSum f‖₂ * ‖rowSum g‖₂ + ‖colSum f‖₂ * ‖colSum g‖₂)`. -/
theorem IsNdlGraph.abs_tensorEdgeBilin_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    {f g : V × V → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |tensorEdgeBilin G f g - ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * univL1Norm f * univL1Norm g| ≤
      lam ^ 2 * univL2Norm f * univL2Norm g + ((d : ℝ) * lam / (n : ℝ)) *
        (univL2Norm (rowSum f) * univL2Norm (rowSum g) +
          univL2Norm (colSum f) * univL2Norm (colSum g)) := by
  rw [univL1Norm_of_nonneg hf, univL1Norm_of_nonneg hg]; exact hG.abs_tensorEdgeBilin_sub_sum_le f g

/-- **Coarse `(d * λ)` tensor counting lemma (nonnegative `L¹` form)**: for any `(n, d, λ)`-graph
`G` on a nonempty finite vertex type `V` and any pointwise nonnegative `f, g : V × V → ℝ`,
`|tensorEdgeBilin G f g - (d² / n²) * ‖f‖₁ * ‖g‖₁| ≤ d * λ * ‖f‖₂ * ‖g‖₂`. -/
theorem IsNdlGraph.abs_tensorEdgeBilin_sub_le_weak {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    {f g : V × V → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |tensorEdgeBilin G f g - ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * univL1Norm f * univL1Norm g| ≤
      (d : ℝ) * lam * univL2Norm f * univL2Norm g := by
  classical
  rw [univL1Norm_of_nonneg hf, univL1Norm_of_nonneg hg]
  have hn_ne : (n : ℝ) ≠ 0 := (hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcard : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hG.card_eq
  let C₁ : V × V → ℝ := fun p ↦
    (G.adjMatrix ℝ *ᵥ fun z ↦ (centeredAdj G n d *ᵥ fun w ↦ g (z, w)) p.2) p.1
  let C₂ : V × V → ℝ := fun p ↦ ((d : ℝ) / (n : ℝ)) * (centeredAdj G n d *ᵥ rowSum g) p.1
  have hsplit : tensorEdgeBilin G f g -
      ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * (∑ p : V × V, f p) * (∑ p : V × V, g p) =
      ∑ p : V × V, f p * (C₁ p + C₂ p) := by
    rw [← div_pow, tensorEdgeBilin_sub_eq_sum G ((d : ℝ) / (n : ℝ)) f g, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [C₁, C₂]; rw [mul_add]; simp_rw [mulVec_eq_sum, rowSum_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by simp only [centeredAdj, Matrix.of_apply]; ring
  have horth : ∑ p : V × V, C₁ p * C₂ p = 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hC₁_sum : ∑ y : V, C₁ (x, y) = 0 := by
      dsimp only [C₁]; simp_rw [mulVec_eq_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ ↦ ?_; rw [← Finset.mul_sum, Finset.sum_comm]
      rw [show ∑ w : V, ∑ y : V, centeredAdj G n d y w * g (z, w) = 0 from
        Finset.sum_eq_zero fun w _ ↦ by rw [← Finset.sum_mul, sum_centeredAdj_col hG w, zero_mul],
        mul_zero]
    dsimp only [C₂]; rw [← Finset.sum_mul, hC₁_sum, zero_mul]
  let gSub : ℝ := ∑ z : V, ∑ w : V, (g (z, w) - univExpect (fun y ↦ g (z, y))) ^ 2
  let gMean : ℝ := ∑ z : V, ∑ _w : V, (univExpect (fun y ↦ g (z, y))) ^ 2
  have hC₁_sq : univL2Norm C₁ ^ 2 ≤ ((d : ℝ) * lam) ^ 2 * gSub := by
    rw [univL2Norm_sq, Fintype.sum_prod_type_right]; dsimp only [C₁, gSub]
    calc ∑ y : V, ∑ x : V,
          ((G.adjMatrix ℝ *ᵥ fun z ↦ (centeredAdj G n d *ᵥ fun w ↦ g (z, w)) y) x) ^ 2
        ≤ ∑ y : V, (d : ℝ) ^ 2 * ∑ z : V, ((centeredAdj G n d *ᵥ fun w ↦ g (z, w)) y) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ sum_sq_adjMatrix_mulVec_le_degree_sq hG.isRegularOfDegree _
      _ = (d : ℝ) ^ 2 * ∑ z : V, ∑ y : V, ((centeredAdj G n d *ᵥ fun w ↦ g (z, w)) y) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (d : ℝ) ^ 2 * (lam ^ 2 * ∑ z : V, ∑ w : V,
            (g (z, w) - univExpect (fun y ↦ g (z, y))) ^ 2) := mul_le_mul_of_nonneg_left
          (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
            sum_sq_centeredAdj_mulVec_le_sub hG _) (sq_nonneg (d : ℝ))
      _ = ((d : ℝ) * lam) ^ 2 *
            ∑ z : V, ∑ w : V, (g (z, w) - univExpect (fun y ↦ g (z, y))) ^ 2 := by ring
  have hC₂_sq : univL2Norm C₂ ^ 2 ≤ ((d : ℝ) * lam) ^ 2 * gMean := by
    have hmean : gMean = (n : ℝ)⁻¹ * ∑ z : V, (rowSum g z) ^ 2 := by
      dsimp only [gMean]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        univExpect_def, rowSum_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by field_simp [hn_ne]
    rw [univL2Norm_sq, Fintype.sum_prod_type, hmean]
    simp only [C₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_pow,
      ← Finset.mul_sum]
    rw [show (n : ℝ) * (((d : ℝ) / (n : ℝ)) ^ 2 *
          ∑ x : V, ((centeredAdj G n d *ᵥ rowSum g) x) ^ 2) =
        ((d : ℝ) ^ 2 / (n : ℝ)) * ∑ x : V, ((centeredAdj G n d *ᵥ rowSum g) x) ^ 2 by
      field_simp [hn_ne]]
    exact (mul_le_mul_of_nonneg_left (sum_sq_centeredAdj_mulVec_le hG (rowSum g))
      (div_nonneg (sq_nonneg (d : ℝ)) (Nat.cast_nonneg n))).trans_eq (by field_simp [hn_ne])
  have hCsum_le : univL2Norm (fun p ↦ C₁ p + C₂ p) ≤ (d : ℝ) * lam * univL2Norm g := by
    have hpyth_C : univL2Norm (fun p ↦ C₁ p + C₂ p) ^ 2 = univL2Norm C₁ ^ 2 + univL2Norm C₂ ^ 2 :=
      by simp only [univL2Norm_sq]; simp_rw [show ∀ p : V × V, (C₁ p + C₂ p) ^ 2 =
          ((C₁ p) ^ 2 + (C₂ p) ^ 2) + 2 * (C₁ p * C₂ p) from fun _ ↦ by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, horth]; ring
    have hpyth_g : gMean + gSub = univL2Norm g ^ 2 := by
      dsimp only [gMean, gSub]; rw [univL2Norm_sq, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ sum_sq_sub_univExpect (fun y ↦ g (z, y))
    exact (sq_le_sq₀ (univL2Norm_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hG.lam_nonneg) (univL2Norm_nonneg g))).mp
      (by rw [hpyth_C, mul_pow]; nlinarith [hC₁_sq, hC₂_sq, hpyth_g])
  rw [hsplit]; exact ((abs_sum_mul_le_univL2Norm f _).trans
    (mul_le_mul_of_nonneg_left hCsum_le (univL2Norm_nonneg f))).trans_eq (by ring)

/-! ### 3. Paley Graph Counterexample on `ZMod 17` to the `d * λ / n²` Denominator Typo -/

private lemma card_paley17_indepTriple : #({0, 3, 6} : Finset (ZMod 17)) = 3 := by decide

private lemma paley17_indepTriple :
    ∀ y ∈ ({0, 3, 6} : Finset (ZMod 17)), ∀ w ∈ ({0, 3, 6} : Finset (ZMod 17)),
      ¬ (y ≠ w ∧ IsSquare (y - w)) := by decide

/-- Concrete counterexample on the `(17, 8, (√17 + 1) / 2)`-Paley graph
`G = FiniteField.paleyGraph (ZMod 17)` with `B = {0, 3, 6}` (an independent set of size `3`, since
`3` and `6` are non-squares modulo `17`) and `f (x, y) = 1` if `y ∈ B` else `0`: all hypotheses of
`IsNdlGraph.abs_tensorEdgeBilin_sub_le` hold, yet replacing the denominator `n = 17` in the
marginal term `(d * λ / n) * (‖rowSum f‖₂² + ‖colSum f‖₂²)` by `n² = 17²` makes the upper bound
strictly smaller than `|tensorEdgeBilin G f f - (d² / n²) * ‖f‖₁²| = 576`. -/
theorem paleyGraph_zmod_17_tensorEdgeBilin_div_sq_counterexample :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let G : SimpleGraph (ZMod 17) := paleyGraph (ZMod 17) (by decide)
    let lam : ℝ := (Real.sqrt 17 + 1) / 2
    let B : Finset (ZMod 17) := {0, 3, 6}
    let f : ZMod 17 × ZMod 17 → ℝ := fun p ↦ if p.2 ∈ B then 1 else 0
    IsNdlGraph G 17 8 lam ∧
      (∀ p : ZMod 17 × ZMod 17, 0 ≤ f p) ∧
      lam ^ 2 * univL2Norm f * univL2Norm f +
          ((8 : ℝ) * lam / (17 : ℝ) ^ 2) *
            (univL2Norm (rowSum f) * univL2Norm (rowSum f) +
              univL2Norm (colSum f) * univL2Norm (colSum f)) <
        |tensorEdgeBilin G f f - ((8 : ℝ) ^ 2 / (17 : ℝ) ^ 2) * univL1Norm f * univL1Norm f| := by
  have hprime : Fact (Nat.Prime 17) := ⟨by decide⟩
  let G : SimpleGraph (ZMod 17) := paleyGraph (ZMod 17) (by decide)
  let lam : ℝ := (Real.sqrt 17 + 1) / 2
  let B : Finset (ZMod 17) := {0, 3, 6}
  let f : ZMod 17 × ZMod 17 → ℝ := fun p ↦ if p.2 ∈ B then 1 else 0
  change IsNdlGraph G 17 8 lam ∧ (∀ p : ZMod 17 × ZMod 17, 0 ≤ f p) ∧
    lam ^ 2 * univL2Norm f * univL2Norm f + ((8 : ℝ) * lam / (17 : ℝ) ^ 2) *
        (univL2Norm (rowSum f) * univL2Norm (rowSum f) +
          univL2Norm (colSum f) * univL2Norm (colSum f)) <
      |tensorEdgeBilin G f f - ((8 : ℝ) ^ 2 / (17 : ℝ) ^ 2) * univL1Norm f * univL1Norm f|
  have hG : IsNdlGraph G 17 8 lam := by
    simpa [G, lam] using isNdlGraph_paleyGraph_zmod (p := 17) (by decide)
  have hf_nonneg : ∀ p : ZMod 17 × ZMod 17, 0 ≤ f p := fun _ ↦ by
    simp only [f]; split_ifs <;> norm_num
  have hB_sum : (∑ y : ZMod 17, if y ∈ B then (1 : ℝ) else 0) = 3 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_paley17_indepTriple
  have hcard17 : (Fintype.card (ZMod 17) : ℝ) = 17 := by simp [ZMod.card]
  have hbilin : tensorEdgeBilin G f f = 0 := by
    classical
    rw [tensorEdgeBilin_eq_sum_adj]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hadj <;> [skip; rfl]
    by_cases hy : y ∈ B
    · by_cases hw : w ∈ B
      · exact absurd ((paleyGraph_adj_iff _).mp hadj.2) (paley17_indepTriple y hy w hw)
      · simp [f, hw]
    · simp [f, hy]
  have hl1 : univL1Norm f = 51 := by
    rw [univL1Norm_of_nonneg hf_nonneg, Fintype.sum_prod_type]
    simp_rw [f, hB_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard17]; norm_num
  have hl2 : univL2Norm f * univL2Norm f = 51 := by
    rw [← sq, univL2Norm_sq, Fintype.sum_prod_type]
    have hsq : ∀ x y : ZMod 17, (f (x, y)) ^ 2 = if y ∈ B then (1 : ℝ) else 0 :=
      fun _ _ ↦ by simp only [f]; split_ifs <;> norm_num
    simp_rw [hsq, hB_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard17]; norm_num
  have hrow : univL2Norm (rowSum f) * univL2Norm (rowSum f) = 153 := by
    rw [← sq, univL2Norm_sq]
    simp_rw [show ∀ x : ZMod 17, rowSum f x = 3 from fun _ ↦ (rowSum_apply f _).trans hB_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard17]; norm_num
  have hcol : univL2Norm (colSum f) * univL2Norm (colSum f) = 867 := by
    rw [← sq, univL2Norm_sq]
    have hc : ∀ y : ZMod 17, (colSum f y) ^ 2 = (289 : ℝ) * if y ∈ B then 1 else 0 := fun y ↦ by
      rw [colSum_apply]; dsimp only [f]
      by_cases hy : y ∈ B <;>
        simp only [hy, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard17] <;>
        norm_num
    simp_rw [hc, ← Finset.mul_sum, hB_sum]; norm_num
  have hlam_lt : lam < 21 / 8 := by
    dsimp only [lam]; linarith [(Real.sqrt_lt' (x := 17) (by norm_num)).mpr (by norm_num :
      (17 : ℝ) < (17 / 4) ^ 2)]
  refine ⟨hG, hf_nonneg, ?_⟩
  rw [mul_assoc (lam ^ 2), mul_assoc ((8 : ℝ) ^ 2 / (17 : ℝ) ^ 2), hbilin, hl1, hl2, hrow, hcol]
  rw [show |(0 : ℝ) - (8 : ℝ) ^ 2 / (17 : ℝ) ^ 2 * (51 * 51)| = 576 by norm_num]
  nlinarith [hG.lam_nonneg, sq_nonneg (21 / 8 - lam)]

end Papers.arxiv_2208_04399
