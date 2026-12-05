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

public import Papers.arxiv_2208_04399.Pseudorandom

/-!
# Uniform Vertex Expectations, `L²` Norms, and Expander Mixing

This module defines the uniform vertex expectation `univExpect` and unnormalized `L²` norm
`univL2Norm` on finite vertex sets and proves the functional, interedge, between-sets, and
within-set expander mixing lemmas for `(n, d, λ)`-graphs.

## Main declarations

* `Papers.arxiv_2208_04399.univExpect`, `univExpect_def`, `univExpect_zero`,
  `univExpect_const`, `univExpect_add`, `univExpect_neg`, `univExpect_smul`,
  `univExpect_sub`, `abs_univExpect_le_of_forall_abs_le`, `univExpect_indicator`:
  uniform vertex expectation API.
* `Papers.arxiv_2208_04399.univL2Norm`, `univL2Norm_def`, `univL2Norm_nonneg`,
  `univL2Norm_sq`, `univL2Norm_zero`, `univL2Norm_neg`, `univL2Norm_smul`,
  `univL2Norm_le_sqrt_card_of_forall_abs_le`, `univL2Norm_indicator`:
  unnormalized `L²` norm API.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_inner_adjMatrix_sub_le`,
  `IsNdlGraph.abs_sum_interedges_sub_le`, `IsNdlGraph.abs_edgeCountBetween_sub_le`,
  `IsNdlGraph.abs_card_edgeFinset_induce_sub_le`:
  functional and setwise expander mixing bounds.

## Source correspondence

* `main.tex`:
  * Lines 100–101: `IsNdlGraph.abs_card_edgeFinset_induce_sub_le`.
  *  (lines 289–295) and lines 1044–1056: `univExpect`, `univL2Norm`,
    `IsNdlGraph.abs_inner_adjMatrix_sub_le`, `IsNdlGraph.abs_sum_interedges_sub_le`,
    `IsNdlGraph.abs_edgeCountBetween_sub_le`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph
open scoped Matrix RealInnerProductSpace

/-! ### 1. Vertex Expectation and Unnormalized `L²` Norm -/

section ExpectAndL2Norm

variable {V : Type*} [Fintype V]

/-- Uniform vertex expectation `(Fintype.card V)⁻¹ * ∑ v : V, f v` of `f : V → ℝ`. -/
noncomputable def univExpect (f : V → ℝ) : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ v : V, f v

/-- Definitional expansion of `univExpect`. -/
theorem univExpect_def (f : V → ℝ) : univExpect f = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, f v := by rfl

/-- Uniform expectation of the zero function is `0`. -/
@[simp, grind =]
theorem univExpect_zero : univExpect (0 : V → ℝ) = 0 := by simp [univExpect_def]

/-- Uniform expectation of a constant function on a nonempty finite type `V` equals `c`. -/
@[simp]
theorem univExpect_const [Nonempty V] (c : ℝ) : univExpect (fun _ : V ↦ c) = c := by
  simp [univExpect_def, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Additivity of `univExpect`. -/
theorem univExpect_add (f g : V → ℝ) : univExpect (f + g) = univExpect f + univExpect g := by
  simp only [univExpect_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Negation equivariance of `univExpect`. -/
theorem univExpect_neg (f : V → ℝ) : univExpect (-f) = -univExpect f := by simp [univExpect_def]

/-- Scalar homogeneity of `univExpect`. -/
theorem univExpect_smul (c : ℝ) (f : V → ℝ) : univExpect (c • f) = c * univExpect f := by
  simp only [univExpect_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Subtraction linearity of `univExpect`. -/
theorem univExpect_sub (f g : V → ℝ) : univExpect (f - g) = univExpect f - univExpect g := by
  simp only [univExpect_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- On a nonempty finite type, a pointwise bound `|f v| ≤ M` implies `|univExpect f| ≤ M`. -/
theorem abs_univExpect_le_of_forall_abs_le [Nonempty V] {f : V → ℝ} {M : ℝ}
    (hf : ∀ v : V, |f v| ≤ M) : |univExpect f| ≤ M := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [univExpect_def, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (Fintype.card V : ℝ)⁻¹ * |∑ v : V, f v|
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f v| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _v : V, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hf v) (inv_nonneg.mpr hn_pos.le)
    _ = M := by simp [hn_pos.ne']

/-- Uniform expectation of the `{0, 1}`-indicator of `A : Finset V` equals `#A / |V|`. -/
@[simp, grind =]
theorem univExpect_indicator (A : Finset V) :
    univExpect ((A : Set V).indicator (1 : V → ℝ)) = (#A : ℝ) / Fintype.card V := by
  classical
  have hite : ∀ v : V, (A : Set V).indicator (1 : V → ℝ) v = if v ∈ A then 1 else 0 :=
    fun v ↦ by simp [Set.indicator_apply]
  simp [univExpect_def, hite, inv_mul_eq_div]

/-- Unnormalized Euclidean `L²` norm `Real.sqrt (∑ v : V, |f v| ^ 2)` of a real-valued function on
a finite type `V`. -/
noncomputable def univL2Norm (f : V → ℝ) : ℝ :=
  Real.sqrt (∑ v : V, |f v| ^ 2)

/-- Definitional expansion of `univL2Norm`. -/
theorem univL2Norm_def (f : V → ℝ) :
    univL2Norm f = Real.sqrt (∑ v : V, |f v| ^ 2) := by rfl

/-- Nonnegativity of `univL2Norm`. -/
theorem univL2Norm_nonneg (f : V → ℝ) : 0 ≤ univL2Norm f :=
  Real.sqrt_nonneg _

/-- Squared unnormalized `L²` norm identity `univL2Norm f ^ 2 = ∑ v : V, f v ^ 2`. -/
@[simp, grind =]
theorem univL2Norm_sq (f : V → ℝ) : univL2Norm f ^ 2 = ∑ v : V, f v ^ 2 := by
  rw [univL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ sq_abs _

/-- Unnormalized `L²` norm of the zero function is `0`. -/
@[simp, grind =]
theorem univL2Norm_zero : univL2Norm (0 : V → ℝ) = 0 := by simp [univL2Norm_def]

/-- Negation invariance of `univL2Norm`. -/
@[simp, grind =]
theorem univL2Norm_neg (f : V → ℝ) : univL2Norm (-f) = univL2Norm f := by simp [univL2Norm_def]

/-- Scalar homogeneity of `univL2Norm`. -/
theorem univL2Norm_smul (c : ℝ) (f : V → ℝ) :
    univL2Norm (c • f) = |c| * univL2Norm f := by
  have hsum : ∑ v : V, |(c • f) v| ^ 2 = |c| ^ 2 * ∑ v : V, |f v| ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by simp [abs_mul, mul_pow]
  rw [univL2Norm_def, univL2Norm_def, hsum, Real.sqrt_mul (sq_nonneg |c|),
    Real.sqrt_sq (abs_nonneg c)]

/-- If `|f v| ≤ 1` for all `v : V`, then `univL2Norm f ≤ Real.sqrt (Fintype.card V)`. -/
theorem univL2Norm_le_sqrt_card_of_forall_abs_le {f : V → ℝ} (hf : ∀ v : V, |f v| ≤ 1) :
    univL2Norm f ≤ Real.sqrt (Fintype.card V) := by
  rw [univL2Norm_def]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ ?_).trans_eq
    (by simp))
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hf v) 2

/-- Unnormalized `L²` norm of the `{0, 1}`-indicator of `A : Finset V` equals `√#A`. -/
@[simp, grind =]
theorem univL2Norm_indicator (A : Finset V) :
    univL2Norm ((A : Set V).indicator (1 : V → ℝ)) = Real.sqrt (#A : ℝ) := by
  classical
  have hite : ∀ v : V, |(A : Set V).indicator (1 : V → ℝ) v| ^ 2 = if v ∈ A then 1 else 0 :=
    fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
  simp [univL2Norm_def, hite]

end ExpectAndL2Norm

/-! ### 2. Functional and Setwise Expander Mixing -/

section ExpanderMixing

/-- **Functional expander mixing lemma (bilinear matrix form)**: for any `(n, d, λ)`-graph `G` on a
nonempty finite vertex type `V` and any functions `f, g : V → ℝ`,
`|⟨f, A g⟩ - d * |V| * 𝔼(f) * 𝔼(g)| ≤ λ * ‖f‖₂ * ‖g‖₂`. -/
theorem IsNdlGraph.abs_inner_adjMatrix_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}
    (hG : IsNdlGraph G n d lam) (f g : V → ℝ) :
    |(∑ u : V, f u * (G.adjMatrix ℝ *ᵥ g) u) -
        (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g| ≤
      lam * univL2Norm f * univL2Norm g := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbd := hG.toDigraph_isSpectralExpander.sub_mean_bilinear_bound
    (fun u ↦ (f u : ℂ)) (fun v ↦ (g v : ℂ))
  have hreal :
      (∑ u : V, ∑ v : V,
        (G.adjMatrix ℝ u v - (d : ℝ) / (Fintype.card V : ℝ)) * f u * g v) =
        (∑ u : V, f u * (G.adjMatrix ℝ *ᵥ g) u) -
          (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g := by
    have hsplit : ∀ u v : V,
        (G.adjMatrix ℝ u v - (d : ℝ) / (Fintype.card V : ℝ)) * f u * g v =
          f u * (G.adjMatrix ℝ u v * g v) -
            ((d : ℝ) / (Fintype.card V : ℝ)) * (f u * g v) := fun _ _ ↦ by ring
    have h1 : (∑ u : V, ∑ v : V, f u * (G.adjMatrix ℝ u v * g v)) =
        ∑ u : V, f u * (G.adjMatrix ℝ *ᵥ g) u :=
      Finset.sum_congr rfl fun u _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have h2 : (∑ u : V, ∑ v : V, ((d : ℝ) / (Fintype.card V : ℝ)) * (f u * g v)) =
        (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, univExpect_def]; field_simp [hn_ne]
    simp_rw [hsplit, Finset.sum_sub_distrib, h1, h2]
  have hcast :
      (∑ u : V, ∑ v : V,
        (G.toDigraph.adjMatrix ℂ u v - (d : ℂ) / (Fintype.card V : ℂ)) * (f u : ℂ) * (g v : ℂ)) =
        (((∑ u : V, f u * (G.adjMatrix ℝ *ᵥ g) u) -
          (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g : ℝ) : ℂ) := by
    rw [← hreal]
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, ← Digraph.ofReal_adjMatrix_apply, toDigraph_adjMatrix_eq]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hbd
  simpa only [Complex.norm_real, Real.norm_eq_abs, univL2Norm_def] using hbd

/-- **Functional expander mixing lemma (`[DecidableRel]`-free interedge form)**: for any
`(n, d, λ)`-graph `G` on a nonempty finite vertex type `V` and any `f, g : V → ℝ`,
`|(∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) - d * |V| * 𝔼(f) * 𝔼(g)| ≤
λ * ‖f‖₂ * ‖g‖₂`. -/
theorem IsNdlGraph.abs_sum_interedges_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (f g : V → ℝ) :
    |(∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) -
        (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g| ≤
      lam * univL2Norm f * univL2Norm g := by
  classical
  have hsum : (∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) =
      ∑ u : V, f u * (G.adjMatrix ℝ *ᵥ g) u := by
    have hinter : G.toDigraph.interedges univ univ =
        (univ ×ˢ univ).filter fun p : V × V ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩; simp [Digraph.mem_interedges_iff]
    rw [hinter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  exact hsum ▸ hG.abs_inner_adjMatrix_sub_le f g

/-- **Between-sets expander mixing lemma**: for any `(n, d, λ)`-graph `G` on a nonempty finite
vertex type `V` and any subsets `A, B : Finset V`,
`|(G.edgeCountBetween A B : ℝ) - (d / n) * #A * #B| ≤ λ * √(#A * #B)`. -/
theorem IsNdlGraph.abs_edgeCountBetween_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (A B : Finset V) :
    |(G.edgeCountBetween A B : ℝ) - (d : ℝ) / (n : ℝ) * (#A : ℝ) * (#B : ℝ)| ≤
      lam * Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hcard : G.edgeCountBetween A B = #(G.toDigraph.interedges A B) :=
    G.edgeCountBetween_eq_card_filter A B
  have hmix := hG.toDigraph_isSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card A B
  rw [← hcard, hG.card_eq] at hmix
  have hrew : (d : ℝ) / (n : ℝ) * ((#A : ℝ) * (#B : ℝ)) =
      (d : ℝ) / (n : ℝ) * (#A : ℝ) * (#B : ℝ) := by field_simp [hn_pos.ne']
  rwa [hrew] at hmix

/-- **Within-set expander mixing lemma**: for any `(n, d, λ)`-graph `G` on a nonempty finite vertex
type `V` and any `U : Finset V`,
`|#(G.induce U).edgeFinset - d * #U ^ 2 / (2 * n)| ≤ λ * #U`. -/
theorem IsNdlGraph.abs_card_edgeFinset_induce_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}
    (hG : IsNdlGraph G n d lam) (U : Finset V) :
    |(#(G.induce (U : Set V)).edgeFinset : ℝ) -
        (d : ℝ) * (#U : ℝ) ^ 2 / (2 * (n : ℝ))| ≤ lam * (#U : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hmix := hG.abs_edgeCountBetween_sub_le U U
  have hedge : G.edgeCountBetween U U = 2 * #(G.induce (U : Set V)).edgeFinset := by
    classical
    rw [← G.card_interedges_self_eq_two_mul_card_edgeFinset_induce U,
      G.edgeCountBetween_eq_card_filter]
    congr 1; ext ⟨u, v⟩; simp [Digraph.mem_interedges_iff, and_assoc]
  rw [hedge, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul_self (Nat.cast_nonneg _)] at hmix
  have hlhs :
      (2 : ℝ) * (#(G.induce (U : Set V)).edgeFinset : ℝ) -
          (d : ℝ) / (n : ℝ) * (#U : ℝ) * (#U : ℝ) =
        2 * ((#(G.induce (U : Set V)).edgeFinset : ℝ) -
          (d : ℝ) * (#U : ℝ) ^ 2 / (2 * (n : ℝ))) := by field_simp [hn_pos.ne']
  rw [hlhs, abs_mul, abs_of_pos two_pos] at hmix
  linarith [mul_nonneg hG.lam_nonneg (Nat.cast_nonneg #U)]

end ExpanderMixing

end Papers.arxiv_2208_04399
