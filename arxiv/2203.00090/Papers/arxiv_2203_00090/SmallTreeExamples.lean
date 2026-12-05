module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v1),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2203_00090.AssignedRatFunc
public import PaperLib.Combinatorics.SimpleGraph.Energy

/-!
# Small Rooted Tree Examples

Formalizes Section 2.2 (, Examples 1 and 2, Figures `\ref{small_tree_1}`–
`\ref{small_tree_4}`) of `main.tex` (`arXiv:2203.00090v1`):

1. **Example 1**: the 8-vertex rooted tree `smallTree1` (`Fin 8`, root `7`),
   its adjacency and Laplacian assigned rational functions `adjAssignedRatFunc` and
   `lapAssignedRatFunc`, the exact characteristic polynomials `(smallTree1.adjMatrix ℚ).charpoly`
   and `(smallTree1.lapMatrix ℚ).charpoly`, the real eigenvalue root multisets of
   `(smallTree1.adjMatrix ℝ).charpoly` and `(smallTree1.lapMatrix ℝ).charpoly`, the simplicity of
   the three cubic roots of $x^3 - 7x^2 + 10x - 2$, and the graph energy
   `smallTree1.energy = Real.sqrt (14 + 2 * Real.sqrt 5) + Real.sqrt (14 - 2 * Real.sqrt 5)`.
2. **Example 2**: the 13-vertex rooted tree `smallTree2` (`Fin 13`,
   root `12`), its adjacency and Laplacian assigned rational functions `adjAssignedRatFunc` and
   `lapAssignedRatFunc`, the exact characteristic polynomials `(smallTree2.adjMatrix ℚ).charpoly`
   and `(smallTree2.lapMatrix ℚ).charpoly`, the six distinct real roots of
   $x^6 - 8x^4 + 12x^2 - 4$ yielding the full real root multiset of
   `(smallTree2.adjMatrix ℝ).charpoly`, and the multiplicities of `0` (`1`) and `1` (`5`) in
   `(smallTree2.lapMatrix ℝ).charpoly`.

## Main declarations

- **Example 1 (`Fin 8`, root `7`)**: `smallTree1`, `smallTree1_isTree`,
  `adjAssignedRatFunc_smallTree1_leaf`, `adjAssignedRatFunc_smallTree1_five`,
  `adjAssignedRatFunc_smallTree1_six`, `adjAssignedRatFunc_smallTree1_seven`,
  `charpoly_adjMatrix_smallTree1`, `charpoly_adjMatrix_smallTree1_real`,
  `roots_charpoly_adjMatrix_smallTree1_real`, `energy_smallTree1`,
  `lapAssignedRatFunc_smallTree1_leaf`, `lapAssignedRatFunc_smallTree1_five`,
  `lapAssignedRatFunc_smallTree1_six`, `lapAssignedRatFunc_smallTree1_seven`,
  `charpoly_lapMatrix_smallTree1`, `exists_three_roots_lapCubic_smallTree1`,
  `roots_charpoly_lapMatrix_smallTree1_real`.
- **Example 2 (`Fin 13`, root `12`)**: `smallTree2`, `smallTree2_isTree`,
  `adjAssignedRatFunc_smallTree2_leaf`, `adjAssignedRatFunc_smallTree2_four`,
  `adjAssignedRatFunc_smallTree2_nine`, `adjAssignedRatFunc_smallTree2_ten`,
  `adjAssignedRatFunc_smallTree2_twelve`, `charpoly_adjMatrix_smallTree2`,
  `exists_six_roots_adjSextic_smallTree2`, `roots_charpoly_adjMatrix_smallTree2_real`,
  `lapAssignedRatFunc_smallTree2_leaf`, `lapAssignedRatFunc_smallTree2_four`,
  `lapAssignedRatFunc_smallTree2_nine`, `lapAssignedRatFunc_smallTree2_ten`,
  `lapAssignedRatFunc_smallTree2_twelve`, `charpoly_lapMatrix_smallTree2`,
  `rootMultiplicity_charpoly_lapMatrix_smallTree2_zero`,
  `rootMultiplicity_charpoly_lapMatrix_smallTree2_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v1`), Section 2.2:
- Example 1 (, Figures `\ref{small_tree_1}` & `\ref{small_tree_2}`,
  lines 356–444): `smallTree1`, `smallTree1_isTree`, `adjAssignedRatFunc_smallTree1_*`,
  `charpoly_adjMatrix_smallTree1`, `charpoly_adjMatrix_smallTree1_real`,
  `roots_charpoly_adjMatrix_smallTree1_real`, `energy_smallTree1`,
  `lapAssignedRatFunc_smallTree1_*`, `charpoly_lapMatrix_smallTree1`,
  `exists_three_roots_lapCubic_smallTree1`, `roots_charpoly_lapMatrix_smallTree1_real`.
- Example 2 (, Figures `\ref{small_tree_3}` & `\ref{small_tree_4}`,
  lines 446–558): `smallTree2`, `smallTree2_isTree`, `adjAssignedRatFunc_smallTree2_*`,
  `charpoly_adjMatrix_smallTree2`, `exists_six_roots_adjSextic_smallTree2`,
  `roots_charpoly_adjMatrix_smallTree2_real`, `lapAssignedRatFunc_smallTree2_*`,
  `charpoly_lapMatrix_smallTree2`, `rootMultiplicity_charpoly_lapMatrix_smallTree2_zero`,
  `rootMultiplicity_charpoly_lapMatrix_smallTree2_one`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Auxiliary Lemmas for Finite Rooted Trees and Rational Functions -/

section Helpers

private lemma isTree_of_connected_and_card_edgeFinset {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreach : ∀ v : Fin n, G.Reachable 0 v)
    (hcard : G.edgeFinset.card + 1 = n) :
    G.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hcard

private lemma childrenFinset_root {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V) :
    hG.childrenFinset o o = G.neighborFinset o := by
  ext w
  simp [IsTree.mem_childrenFinset_iff, IsTree.isChild_def]

private lemma childrenFinset_of_isChild {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o p v : V}
    (hp : hG.IsChild o p v) :
    hG.childrenFinset o v = (G.neighborFinset v).erase p := by
  ext w
  simp only [IsTree.mem_childrenFinset_iff, Finset.mem_erase, mem_neighborFinset]
  refine ⟨fun hw ↦ ⟨?_, hw.adj⟩, fun ⟨hne, hadj⟩ ↦ ?_⟩
  · rintro rfl
    exact hw.ne (hG.isAncestor_antisymm hw.isAncestor hp.isAncestor)
  · rcases hG.adj_iff_isChild_or_isChild.mp hadj with hvw | hwv
    · exact hvw
    · exact False.elim (hne (hwv.unique_parent hp))

private lemma sub_mul_inv_eq_div {K : Type*} [Field K] (a n d num : K)
    (hd : d ≠ 0) (h : a * d - n = num) :
    a - n * d⁻¹ = num / d := by
  symm
  rw [div_eq_iff hd, sub_mul, mul_assoc, inv_mul_cancel₀ hd, mul_one, h]

private lemma sub_add_div_eq_div {K : Type*} [Field K] (a b c d e num den : K)
    (hc : c ≠ 0) (he : e ≠ 0) (hden : den ≠ 0)
    (h : (a * c * e - b * e - d * c) * den = num * (c * e)) :
    a - (b / c + d / e) = num / den := by
  have hce : c * e ≠ 0 := mul_ne_zero hc he
  have h1 : a - (b / c + d / e) = (a * c * e - b * e - d * c) / (c * e) := by
    rw [div_add_div _ _ hc he, sub_div' hce]
    ring
  rw [h1, div_eq_div_iff hce hden]
  exact h

private lemma sub_add_three_div_eq_div {K : Type*} [Field K]
    (a b₁ c₁ b₂ c₂ b₃ c₃ num den : K)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hden : den ≠ 0)
    (h : (a * c₁ * c₂ * c₃ - b₁ * c₂ * c₃ - b₂ * c₁ * c₃ - b₃ * c₁ * c₂) * den =
      num * (c₁ * c₂ * c₃)) :
    a - (b₁ / c₁ + (b₂ / c₂ + b₃ / c₃)) = num / den := by
  have hc₂₃ : c₂ * c₃ ≠ 0 := mul_ne_zero hc₂ hc₃
  have hc₁₂₃ : c₁ * (c₂ * c₃) ≠ 0 := mul_ne_zero hc₁ hc₂₃
  have h1 :
      a - (b₁ / c₁ + (b₂ / c₂ + b₃ / c₃)) =
        (a * c₁ * c₂ * c₃ - b₁ * c₂ * c₃ - b₂ * c₁ * c₃ - b₃ * c₁ * c₂) /
          (c₁ * (c₂ * c₃)) := by
    rw [div_add_div _ _ hc₂ hc₃, div_add_div _ _ hc₁ hc₂₃, sub_div' hc₁₂₃]
    ring
  rw [h1, div_eq_div_iff hc₁₂₃ hden]
  calc
    (a * c₁ * c₂ * c₃ - b₁ * c₂ * c₃ - b₂ * c₁ * c₃ - b₃ * c₁ * c₂) * den =
        num * (c₁ * c₂ * c₃) := h
    _ = num * (c₁ * (c₂ * c₃)) := by ring

private lemma ratFunc_algebraMap_ne_zero_of_eval_three (p : ℚ[X]) (hp : p.eval 3 ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  intro h0
  have hp0 : p = 0 := RatFunc.algebraMap_injective ℚ (h0.trans (map_zero _).symm)
  exact hp (by simp [hp0])

private lemma ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  simpa using ratFunc_algebraMap_ne_zero_of_eval_three Polynomial.X (by norm_num)

private lemma ratFunc_X_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three (Polynomial.X - 1) (by norm_num)
  simpa only [map_sub, map_one, RatFunc.algebraMap_X] using h

private lemma ratFunc_X_sq_sub_two_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - 2 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three (Polynomial.X ^ 2 - 2) (by norm_num)
  simpa only [map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_X_sq_sub_three_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - 3 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three (Polynomial.X ^ 2 - 3) (by norm_num)
  simpa only [map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_X_sq_sub_four_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - 4 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three (Polynomial.X ^ 2 - 4) (by norm_num)
  simpa only [map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_X_sq_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three (Polynomial.X ^ 2 - 1) (by norm_num)
  simpa only [map_sub, map_pow, map_one, RatFunc.algebraMap_X] using h

private lemma ratFunc_lapDenom1_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 2 - 4 * RatFunc.X + 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three
    (Polynomial.X ^ 2 - 4 * Polynomial.X + 1) (by norm_num)
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_lapDenom2_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 2 - 5 * RatFunc.X + 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three
    (Polynomial.X ^ 2 - 5 * Polynomial.X + 1) (by norm_num)
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_lapDenom3_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 2 - 6 * RatFunc.X + 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three
    (Polynomial.X ^ 2 - 6 * Polynomial.X + 1) (by norm_num)
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h

private lemma ratFunc_lapDenom4_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 4 - 9 * RatFunc.X ^ 3 + 22 * RatFunc.X ^ 2 -
      11 * RatFunc.X + 1 ≠ 0 := by
  have h := ratFunc_algebraMap_ne_zero_of_eval_three
    (Polynomial.X ^ 4 - 9 * Polynomial.X ^ 3 + 22 * Polynomial.X ^ 2 -
      11 * Polynomial.X + 1) (by norm_num)
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ f r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := intermediate_value_Icc hab hf.continuousOn h0
  refine ⟨r, lt_of_le_of_ne har ?_, lt_of_le_of_ne hrb ?_, hr⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_root_Ioo_of_pos_neg {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ f r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := intermediate_value_Icc' hab hf.continuousOn h0
  refine ⟨r, lt_of_le_of_ne har ?_, lt_of_le_of_ne hrb ?_, hr⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma eq_prod_three_linear_of_monic_of_isRoot {p : ℝ[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : p.IsRoot r₁) (hr₂ : p.IsRoot r₂) (hr₃ : p.IsRoot r₃) :
    p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) := by
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hq₁_r₂ : q₁.IsRoot r₂ := by
    have hev := congrArg (Polynomial.eval r₂) hq₁
    simp only [hr₂.eq_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_eq_mul] at hev
    exact hev.resolve_left (sub_ne_zero.mpr (ne_of_gt h12))
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_r₂
  have hq₂_r₃ : q₂.IsRoot r₃ := by
    have hev := congrArg (Polynomial.eval r₃) (hq₁.trans (by rw [hq₂]))
    simp only [hr₃.eq_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_eq_mul] at hev
    have h31 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans h12 h23))
    have h32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h23)
    exact (mul_eq_zero.mp (hev.resolve_left h31)).resolve_left h32
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_r₃
  let lin : ℝ[X] :=
    (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)
  have hdvd : lin ∣ p := ⟨q₃, by dsimp only [lin]; rw [hq₁, hq₂, hq₃]; ring⟩
  have hlin_mon : lin.Monic :=
    ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)
  have hlin_deg : lin.natDegree = 3 := by
    dsimp only [lin]
    rw [Polynomial.natDegree_mul
      ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).ne_zero
      (Polynomial.monic_X_sub_C r₃).ne_zero,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r₁).ne_zero
      (Polynomial.monic_X_sub_C r₂).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hlin_mon hmon hdvd
    (by rw [hdeg, hlin_deg])

end Helpers

/-! ### 2. Example 1: 8-Vertex Rooted Tree -/

section Example1

/-- Parent map defining the rooted tree `smallTree1` on `Fin 8` with root `7`. -/
def smallTree1Parent : Fin 8 → Option (Fin 8)
  | 0 | 1 => some 5
  | 2 | 3 | 4 => some 6
  | 5 | 6 => some 7
  | 7 => none

/-- Boolean adjacency predicate for `smallTree1`. -/
def smallTree1Adj (u v : Fin 8) : Bool :=
  smallTree1Parent u == some v || smallTree1Parent v == some u

/-- Symmetry of `smallTree1Adj`. -/
theorem smallTree1Adj_symm (u v : Fin 8) :
    smallTree1Adj u v = true → smallTree1Adj v u = true := by
  revert u v; decide

/-- Irreflexivity of `smallTree1Adj`. -/
theorem smallTree1Adj_irrefl (u : Fin 8) :
    ¬(smallTree1Adj u u = true) := by
  revert u; decide

/-- The 8-vertex rooted tree $T$ on `Fin 8`, with root `7` ($u_8$), children `5, 6` ($u_6, u_7$),
`5` having children `0, 1` ($u_1, u_2$), and `6` having children `2, 3, 4` ($u_3, u_4, u_5$). -/
def smallTree1 : SimpleGraph (Fin 8) where
  Adj u v := smallTree1Adj u v = true
  symm := ⟨fun _ _ h ↦ smallTree1Adj_symm _ _ h⟩
  loopless := ⟨fun _ h ↦ smallTree1Adj_irrefl _ h⟩

/-- Decidability of adjacency in `smallTree1`. -/
instance instDecidableRelSmallTree1Adj : DecidableRel smallTree1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (smallTree1Adj u v = true))

/-- `smallTree1` is a tree. -/
theorem smallTree1_isTree : smallTree1.IsTree := by
  refine isTree_of_connected_and_card_edgeFinset smallTree1 (fun v ↦ ?_) (by decide)
  have h05 : smallTree1.Reachable 0 5 := Adj.reachable (by decide)
  have h57 : smallTree1.Reachable 5 7 := Adj.reachable (by decide)
  have h76 : smallTree1.Reachable 7 6 := Adj.reachable (by decide)
  fin_cases v
  · exact Reachable.refl 0
  · exact h05.trans (Adj.reachable (by decide))
  · exact h05.trans (h57.trans (h76.trans (Adj.reachable (by decide))))
  · exact h05.trans (h57.trans (h76.trans (Adj.reachable (by decide))))
  · exact h05.trans (h57.trans (h76.trans (Adj.reachable (by decide))))
  · exact h05
  · exact h05.trans (h57.trans h76)
  · exact h05.trans h57

private lemma smallTree1_neighborFinset_seven :
    smallTree1.neighborFinset 7 = ({5, 6} : Finset (Fin 8)) := by
  decide

private lemma smallTree1_childrenFinset_seven :
    smallTree1_isTree.childrenFinset 7 7 = ({5, 6} : Finset (Fin 8)) := by
  rw [childrenFinset_root, smallTree1_neighborFinset_seven]

private lemma smallTree1_childrenFinset_five :
    smallTree1_isTree.childrenFinset 7 5 = ({0, 1} : Finset (Fin 8)) := by
  have h5 : smallTree1_isTree.IsChild 7 7 5 := by
    rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_seven]; decide
  rw [childrenFinset_of_isChild smallTree1_isTree h5]; decide

private lemma smallTree1_childrenFinset_six :
    smallTree1_isTree.childrenFinset 7 6 = ({2, 3, 4} : Finset (Fin 8)) := by
  have h6 : smallTree1_isTree.IsChild 7 7 6 := by
    rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_seven]; decide
  rw [childrenFinset_of_isChild smallTree1_isTree h6]; decide

private lemma smallTree1_childrenFinset_leaf {v : Fin 8}
    (hv : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) :
    smallTree1_isTree.childrenFinset 7 v = ∅ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [childrenFinset_of_isChild smallTree1_isTree (p := 5)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_five]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree1_isTree (p := 5)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_five]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree1_isTree (p := 6)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_six]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree1_isTree (p := 6)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_six]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree1_isTree (p := 6)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree1_childrenFinset_six]; decide)]; decide

/-- Adjacency assigned rational function at the leaves `0, 1, 2, 3, 4` ($u_1, \dots, u_5$) of
`smallTree1`: $\mathcal{G}(u_j, x) = x$. -/
theorem adjAssignedRatFunc_smallTree1_leaf {v : Fin 8}
    (hv : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) :
    adjAssignedRatFunc smallTree1_isTree 7 ℚ v = RatFunc.X :=
  adjAssignedRatFunc_of_childrenFinset_eq_empty smallTree1_isTree 7 ℚ
    (smallTree1_childrenFinset_leaf hv)

/-- Adjacency assigned rational function at vertex `5` ($u_6$) of `smallTree1`:
$\mathcal{G}(u_6, x) = x - \frac{2}{x} = \frac{x^2 - 2}{x}$. -/
theorem adjAssignedRatFunc_smallTree1_five :
    adjAssignedRatFunc smallTree1_isTree 7 ℚ 5 = (RatFunc.X ^ 2 - 2) / RatFunc.X := by
  rw [adjAssignedRatFunc_eq, smallTree1_childrenFinset_five]
  have h01 : ({0, 1} : Finset (Fin 8)) = insert 0 {1} := rfl
  rw [h01, Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree1_leaf (by decide), adjAssignedRatFunc_smallTree1_leaf (by decide)]
  rw [show (RatFunc.X : RatFunc ℚ) - (RatFunc.X⁻¹ + RatFunc.X⁻¹) =
    RatFunc.X - 2 * RatFunc.X⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_ne_zero (by ring)

/-- Adjacency assigned rational function at vertex `6` ($u_7$) of `smallTree1`:
$\mathcal{G}(u_7, x) = x - \frac{3}{x} = \frac{x^2 - 3}{x}$. -/
theorem adjAssignedRatFunc_smallTree1_six :
    adjAssignedRatFunc smallTree1_isTree 7 ℚ 6 = (RatFunc.X ^ 2 - 3) / RatFunc.X := by
  rw [adjAssignedRatFunc_eq, smallTree1_childrenFinset_six]
  have h234 : ({2, 3, 4} : Finset (Fin 8)) = insert 2 (insert 3 {4}) := rfl
  rw [h234, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree1_leaf (by decide), adjAssignedRatFunc_smallTree1_leaf (by decide),
    adjAssignedRatFunc_smallTree1_leaf (by decide)]
  rw [show (RatFunc.X : RatFunc ℚ) - (RatFunc.X⁻¹ + (RatFunc.X⁻¹ + RatFunc.X⁻¹)) =
    RatFunc.X - 3 * RatFunc.X⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_ne_zero (by ring)

/-- Adjacency assigned rational function at the root `7` ($u_8$) of `smallTree1`:
$\mathcal{G}(u_8, x) = \frac{x^5 - 7x^3 + 11x}{(x^2 - 2)(x^2 - 3)}$. -/
theorem adjAssignedRatFunc_smallTree1_seven :
    adjAssignedRatFunc smallTree1_isTree 7 ℚ 7 =
      (RatFunc.X ^ 5 - 7 * RatFunc.X ^ 3 + 11 * RatFunc.X) /
        ((RatFunc.X ^ 2 - 2) * (RatFunc.X ^ 2 - 3)) := by
  rw [adjAssignedRatFunc_eq, smallTree1_childrenFinset_seven]
  have h56 : ({5, 6} : Finset (Fin 8)) = insert 5 {6} := rfl
  rw [h56, Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree1_five, adjAssignedRatFunc_smallTree1_six, inv_div, inv_div]
  refine sub_add_div_eq_div _ _ _ _ _ _ _
    ratFunc_X_sq_sub_two_ne_zero ratFunc_X_sq_sub_three_ne_zero
    (mul_ne_zero ratFunc_X_sq_sub_two_ne_zero ratFunc_X_sq_sub_three_ne_zero) (by ring)

/-- Characteristic polynomial of the adjacency matrix of `smallTree1`:
$P(T, x) = x^4 (x^4 - 7x^2 + 11)$. -/
theorem charpoly_adjMatrix_smallTree1 :
    (smallTree1.adjMatrix ℚ).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X ^ 4 - 7 * Polynomial.X ^ 2 + 11) := by
  apply RatFunc.algebraMap_injective ℚ
  rw [charpoly_adjMatrix_eq_prod_adjAssignedRatFunc smallTree1_isTree 7 ℚ, Fin.prod_univ_eight]
  rw [adjAssignedRatFunc_smallTree1_leaf (by decide),
    adjAssignedRatFunc_smallTree1_leaf (by decide), adjAssignedRatFunc_smallTree1_leaf (by decide),
    adjAssignedRatFunc_smallTree1_leaf (by decide), adjAssignedRatFunc_smallTree1_leaf (by decide),
    adjAssignedRatFunc_smallTree1_five, adjAssignedRatFunc_smallTree1_six,
    adjAssignedRatFunc_smallTree1_seven]
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  set q1 : RatFunc ℚ := RatFunc.X ^ 2 - 2
  set q2 : RatFunc ℚ := RatFunc.X ^ 2 - 3
  set num : RatFunc ℚ := RatFunc.X ^ 5 - 7 * RatFunc.X ^ 3 + 11 * RatFunc.X
  have h1 : (q1 / RatFunc.X) * ((q2 / RatFunc.X) * (num / (q1 * q2))) = num / RatFunc.X ^ 2 := by
    have hc : q1 * q2 ≠ 0 :=
      mul_ne_zero ratFunc_X_sq_sub_two_ne_zero ratFunc_X_sq_sub_three_ne_zero
    rw [div_mul_div_comm, div_mul_div_comm, show q1 * (q2 * num) = num * (q1 * q2) by ring,
      show RatFunc.X * (RatFunc.X * (q1 * q2)) = RatFunc.X ^ 2 * (q1 * q2) by ring,
      mul_div_mul_right _ _ hc]
  have hgroup :
      (RatFunc.X : RatFunc ℚ) * RatFunc.X * RatFunc.X * RatFunc.X * RatFunc.X *
        (q1 / RatFunc.X) * (q2 / RatFunc.X) * (num / (q1 * q2)) =
        RatFunc.X ^ 5 * ((q1 / RatFunc.X) * ((q2 / RatFunc.X) * (num / (q1 * q2)))) := by ring
  rw [hgroup, h1, mul_div_assoc', div_eq_iff (pow_ne_zero 2 ratFunc_X_ne_zero)]
  dsimp only [num]; ring

/-- Linear factorization of `(smallTree1.adjMatrix ℝ).charpoly` over `ℝ` into `X ^ 4` and the four
simple root factors $x \mp \sqrt{(7 \pm \sqrt{5})/2}$. -/
theorem charpoly_adjMatrix_smallTree1_real :
    (smallTree1.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 4 *
        ((Polynomial.X - Polynomial.C (Real.sqrt ((7 + Real.sqrt 5) / 2))) *
         (Polynomial.X + Polynomial.C (Real.sqrt ((7 + Real.sqrt 5) / 2))) *
         (Polynomial.X - Polynomial.C (Real.sqrt ((7 - Real.sqrt 5) / 2))) *
         (Polynomial.X + Polynomial.C (Real.sqrt ((7 - Real.sqrt 5) / 2)))) := by
  have hmap : ((smallTree1.adjMatrix ℚ).charpoly).map (algebraMap ℚ ℝ) =
      (smallTree1.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j
    simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, charpoly_adjMatrix_smallTree1]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X]
  congr 1
  set r₁ : ℝ := Real.sqrt ((7 + Real.sqrt 5) / 2)
  set r₂ : ℝ := Real.sqrt ((7 - Real.sqrt 5) / 2)
  have h5_nonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_le_seven : Real.sqrt 5 ≤ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr₁_sq : r₁ ^ 2 = (7 + Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
  have hr₂_sq : r₂ ^ 2 = (7 - Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : r₁ ^ 2 + r₂ ^ 2 = 7 := by linarith
  have hprod : r₁ ^ 2 * r₂ ^ 2 = 11 := by
    rw [hr₁_sq, hr₂_sq]
    calc
      (7 + Real.sqrt 5) / 2 * ((7 - Real.sqrt 5) / 2) = (49 - Real.sqrt 5 ^ 2) / 4 := by ring
      _ = 11 := by rw [h5_sq]; norm_num
  have hpoly :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X + Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) * (Polynomial.X + Polynomial.C r₂) =
        Polynomial.X ^ 4 - Polynomial.C (r₁ ^ 2 + r₂ ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ ^ 2 * r₂ ^ 2) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hpoly, hsum, hprod]
  simp only [Polynomial.C_ofNat]

/-- Real root multiset of `(smallTree1.adjMatrix ℝ).charpoly`: `0` with multiplicity `4` and
$\pm \sqrt{(7 \pm \sqrt{5})/2}$ each with multiplicity `1`. -/
theorem roots_charpoly_adjMatrix_smallTree1_real :
    ((smallTree1.adjMatrix ℝ).charpoly).roots =
      {0, 0, 0, 0,
        Real.sqrt ((7 + Real.sqrt 5) / 2), -Real.sqrt ((7 + Real.sqrt 5) / 2),
        Real.sqrt ((7 - Real.sqrt 5) / 2), -Real.sqrt ((7 - Real.sqrt 5) / 2)} := by
  rw [charpoly_adjMatrix_smallTree1_real]
  set r₁ : ℝ := Real.sqrt ((7 + Real.sqrt 5) / 2)
  set r₂ : ℝ := Real.sqrt ((7 - Real.sqrt 5) / 2)
  have hX4 : (Polynomial.X : ℝ[X]) ^ 4 ≠ 0 := pow_ne_zero 4 Polynomial.X_ne_zero
  have hf1 : (Polynomial.X - Polynomial.C r₁ : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C r₁).ne_zero
  have hf2 : (Polynomial.X + Polynomial.C r₁ : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-r₁)).ne_zero
  have hf3 : (Polynomial.X - Polynomial.C r₂ : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C r₂).ne_zero
  have hf4 : (Polynomial.X + Polynomial.C r₂ : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-r₂)).ne_zero
  have h12 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X + Polynomial.C r₁) ≠ 0 :=
    mul_ne_zero hf1 hf2
  have h123 := mul_ne_zero h12 hf3
  have h1234 := mul_ne_zero h123 hf4
  rw [Polynomial.roots_mul (mul_ne_zero hX4 h1234), Polynomial.roots_mul h1234,
    Polynomial.roots_mul h123, Polynomial.roots_mul h12, Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
  ext x
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_cons, Multiset.count_singleton]; ring

/-- Graph energy of `smallTree1`:
$\mathcal{E}(T) = \sqrt{14 + 2\sqrt{5}} + \sqrt{14 - 2\sqrt{5}}$. -/
theorem energy_smallTree1 :
    smallTree1.energy =
      Real.sqrt (14 + 2 * Real.sqrt 5) + Real.sqrt (14 - 2 * Real.sqrt 5) := by
  rw [energy_def]
  have hsum : ∑ i : Fin (Fintype.card (Fin 8)), |smallTree1.adjEigenvalues i| =
      (Multiset.map (fun x : ℝ ↦ |x|) ((smallTree1.adjMatrix ℝ).charpoly).roots).sum := by
    rw [smallTree1.roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  rw [hsum, roots_charpoly_adjMatrix_smallTree1_real]
  set r₁ : ℝ := Real.sqrt ((7 + Real.sqrt 5) / 2)
  set r₂ : ℝ := Real.sqrt ((7 - Real.sqrt 5) / 2)
  have hr₁_nonneg : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hm : (Multiset.map (fun x : ℝ ↦ |x|) {0, 0, 0, 0, r₁, -r₁, r₂, -r₂}).sum =
      2 * r₁ + 2 * r₂ := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, abs_zero, abs_neg,
      abs_of_nonneg hr₁_nonneg, abs_of_nonneg hr₂_nonneg]; ring
  rw [hm]
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 2 * r₁ = Real.sqrt (14 + 2 * Real.sqrt 5) := by
    rw [show r₁ = Real.sqrt ((7 + Real.sqrt 5) / 2) from rfl]
    nth_rw 1 [htwo]; rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have h2 : 2 * r₂ = Real.sqrt (14 - 2 * Real.sqrt 5) := by
    rw [show r₂ = Real.sqrt ((7 - Real.sqrt 5) / 2) from rfl]
    nth_rw 1 [htwo]; rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [h1, h2]

/-- Laplacian assigned rational function at the leaves `0, 1, 2, 3, 4` ($u_1, \dots, u_5$) of
`smallTree1`: $\mathcal{H}(u_j, x) = x - 1$. -/
theorem lapAssignedRatFunc_smallTree1_leaf {v : Fin 8}
    (hv : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) :
    lapAssignedRatFunc smallTree1_isTree 7 ℚ v = RatFunc.X - 1 := by
  rw [lapAssignedRatFunc_of_childrenFinset_eq_empty smallTree1_isTree 7 ℚ
    (smallTree1_childrenFinset_leaf hv)]
  have hdeg : smallTree1.degree v = 1 := by
    rw [← smallTree1.card_neighborFinset_eq_degree]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hdeg]; norm_num

/-- Laplacian assigned rational function at vertex `5` ($u_6$) of `smallTree1`:
$\mathcal{H}(u_6, x) = x - 3 - \frac{2}{x - 1} = \frac{x^2 - 4x + 1}{x - 1}$. -/
theorem lapAssignedRatFunc_smallTree1_five :
    lapAssignedRatFunc smallTree1_isTree 7 ℚ 5 =
      (RatFunc.X ^ 2 - 4 * RatFunc.X + 1) / (RatFunc.X - 1) := by
  rw [lapAssignedRatFunc_eq, smallTree1_childrenFinset_five]
  have hdeg : smallTree1.degree 5 = 3 := by
    rw [← smallTree1.card_neighborFinset_eq_degree]; decide
  have h01 : ({0, 1} : Finset (Fin 8)) = insert 0 {1} := rfl
  rw [hdeg, h01, Finset.sum_insert (by decide), Finset.sum_singleton,
    lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_leaf (by decide)]; norm_num
  rw [show (RatFunc.X : RatFunc ℚ) - 3 - ((RatFunc.X - 1)⁻¹ + (RatFunc.X - 1)⁻¹) =
    (RatFunc.X - 3) - 2 * (RatFunc.X - 1)⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_sub_one_ne_zero (by ring)

/-- Laplacian assigned rational function at vertex `6` ($u_7$) of `smallTree1`:
$\mathcal{H}(u_7, x) = x - 4 - \frac{3}{x - 1} = \frac{x^2 - 5x + 1}{x - 1}$. -/
theorem lapAssignedRatFunc_smallTree1_six :
    lapAssignedRatFunc smallTree1_isTree 7 ℚ 6 =
      (RatFunc.X ^ 2 - 5 * RatFunc.X + 1) / (RatFunc.X - 1) := by
  rw [lapAssignedRatFunc_eq, smallTree1_childrenFinset_six]
  have hdeg : smallTree1.degree 6 = 4 := by
    rw [← smallTree1.card_neighborFinset_eq_degree]; decide
  have h234 : ({2, 3, 4} : Finset (Fin 8)) = insert 2 (insert 3 {4}) := rfl
  rw [hdeg, h234, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_leaf (by decide)]; norm_num
  rw [show (RatFunc.X : RatFunc ℚ) - 4 -
    ((RatFunc.X - 1)⁻¹ + ((RatFunc.X - 1)⁻¹ + (RatFunc.X - 1)⁻¹)) =
    (RatFunc.X - 4) - 3 * (RatFunc.X - 1)⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_sub_one_ne_zero (by ring)

/-- Laplacian assigned rational function at the root `7` ($u_8$) of `smallTree1`:
$\mathcal{H}(u_8, x) = \frac{x^5 - 11x^4 + 38x^3 - 42x^2 + 8x}{(x^2 - 4x + 1)(x^2 - 5x + 1)}$. -/
theorem lapAssignedRatFunc_smallTree1_seven :
    lapAssignedRatFunc smallTree1_isTree 7 ℚ 7 =
      (RatFunc.X ^ 5 - 11 * RatFunc.X ^ 4 + 38 * RatFunc.X ^ 3 - 42 * RatFunc.X ^ 2 +
        8 * RatFunc.X) /
        ((RatFunc.X ^ 2 - 4 * RatFunc.X + 1) * (RatFunc.X ^ 2 - 5 * RatFunc.X + 1)) := by
  rw [lapAssignedRatFunc_eq, smallTree1_childrenFinset_seven]
  have hdeg : smallTree1.degree 7 = 2 := by
    rw [← smallTree1.card_neighborFinset_eq_degree, smallTree1_neighborFinset_seven]; decide
  have h56 : ({5, 6} : Finset (Fin 8)) = insert 5 {6} := rfl
  rw [hdeg, h56, Finset.sum_insert (by decide), Finset.sum_singleton,
    lapAssignedRatFunc_smallTree1_five, lapAssignedRatFunc_smallTree1_six,
    inv_div, inv_div]; norm_num
  refine sub_add_div_eq_div _ _ _ _ _ _ _
    ratFunc_lapDenom1_ne_zero ratFunc_lapDenom2_ne_zero
    (mul_ne_zero ratFunc_lapDenom1_ne_zero ratFunc_lapDenom2_ne_zero) (by ring)

/-- Characteristic polynomial of the Laplacian matrix of `smallTree1`:
$Q(T, x) = x(x - 1)^3 (x - 4)(x^3 - 7x^2 + 10x - 2)$. -/
theorem charpoly_lapMatrix_smallTree1 :
    (smallTree1.lapMatrix ℚ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ 3 * (Polynomial.X - 4) *
        (Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 2) := by
  apply RatFunc.algebraMap_injective ℚ
  rw [charpoly_lapMatrix_eq_prod_lapAssignedRatFunc smallTree1_isTree 7 ℚ, Fin.prod_univ_eight]
  rw [lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_leaf (by decide), lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_leaf (by decide), lapAssignedRatFunc_smallTree1_leaf (by decide),
    lapAssignedRatFunc_smallTree1_five, lapAssignedRatFunc_smallTree1_six,
    lapAssignedRatFunc_smallTree1_seven]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, RatFunc.algebraMap_X]
  set q1 : RatFunc ℚ := RatFunc.X ^ 2 - 4 * RatFunc.X + 1
  set q2 : RatFunc ℚ := RatFunc.X ^ 2 - 5 * RatFunc.X + 1
  set num : RatFunc ℚ :=
    RatFunc.X ^ 5 - 11 * RatFunc.X ^ 4 + 38 * RatFunc.X ^ 3 - 42 * RatFunc.X ^ 2 + 8 * RatFunc.X
  have h1 :
      (q1 / (RatFunc.X - 1)) * ((q2 / (RatFunc.X - 1)) * (num / (q1 * q2))) =
        num / (RatFunc.X - 1) ^ 2 := by
    have hc : q1 * q2 ≠ 0 := mul_ne_zero ratFunc_lapDenom1_ne_zero ratFunc_lapDenom2_ne_zero
    rw [div_mul_div_comm, div_mul_div_comm, show q1 * (q2 * num) = num * (q1 * q2) by ring,
      show (RatFunc.X - 1) * ((RatFunc.X - 1) * (q1 * q2)) =
        (RatFunc.X - 1) ^ 2 * (q1 * q2) by ring, mul_div_mul_right _ _ hc]
  have hgroup :
      ((RatFunc.X : RatFunc ℚ) - 1) * (RatFunc.X - 1) * (RatFunc.X - 1) * (RatFunc.X - 1) *
        (RatFunc.X - 1) * (q1 / (RatFunc.X - 1)) * (q2 / (RatFunc.X - 1)) * (num / (q1 * q2)) =
        (RatFunc.X - 1) ^ 5 *
          ((q1 / (RatFunc.X - 1)) * ((q2 / (RatFunc.X - 1)) * (num / (q1 * q2)))) := by ring
  rw [hgroup, h1, mul_div_assoc', div_eq_iff (pow_ne_zero 2 ratFunc_X_sub_one_ne_zero)]
  dsimp only [num]; ring

/-- The cubic polynomial $x^3 - 7x^2 + 10x - 2$ has three distinct real roots
$0 < r_1 < 1 < r_2 < 3$ and $4 < r_3 < 6$, all distinct from $0, 1, 4$. -/
theorem exists_three_roots_lapCubic_smallTree1 :
    ∃ r₁ r₂ r₃ : ℝ,
      0 < r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧ r₂ < 3 ∧ 4 < r₃ ∧ r₃ < 6 ∧
        (Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 2 : ℝ[X]).IsRoot r₁ ∧
        (Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 2 : ℝ[X]).IsRoot r₂ ∧
        (Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 2 : ℝ[X]).IsRoot r₃ := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 7 * x ^ 2 + 10 * x - 2
  have hf : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨r₁, hr₁_lo, hr₁_hi, hr₁⟩ := exists_root_Ioo_of_neg_pos hf (by norm_num : (0 : ℝ) ≤ 1)
    (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  obtain ⟨r₂, hr₂_lo, hr₂_hi, hr₂⟩ := exists_root_Ioo_of_pos_neg hf (by norm_num : (1 : ℝ) ≤ 3)
    (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  obtain ⟨r₃, hr₃_lo, hr₃_hi, hr₃⟩ := exists_root_Ioo_of_neg_pos hf (by norm_num : (4 : ℝ) ≤ 6)
    (by dsimp only [f]; norm_num) (by dsimp only [f]; norm_num)
  exact ⟨r₁, r₂, r₃, hr₁_lo, hr₁_hi, hr₂_lo, hr₂_hi, hr₃_lo, hr₃_hi,
    by simpa [Polynomial.IsRoot, f] using hr₁,
    by simpa [Polynomial.IsRoot, f] using hr₂,
    by simpa [Polynomial.IsRoot, f] using hr₃⟩

/-- Real root multiset of `(smallTree1.lapMatrix ℝ).charpoly`: simple eigenvalues `0` and `4`,
eigenvalue `1` of multiplicity `3`, and three simple real eigenvalues `r₁, r₂, r₃` with
`0 < r₁ < 1 < r₂ < 3` and `4 < r₃ < 6`. -/
theorem roots_charpoly_lapMatrix_smallTree1_real :
    ∃ r₁ r₂ r₃ : ℝ,
      0 < r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧ r₂ < 3 ∧ 4 < r₃ ∧ r₃ < 6 ∧
        ((smallTree1.lapMatrix ℝ).charpoly).roots = {0, 1, 1, 1, 4, r₁, r₂, r₃} := by
  obtain ⟨r₁, r₂, r₃, h01, h11, h12, h23, h43, h36, hr₁, hr₂, hr₃⟩ :=
    exists_three_roots_lapCubic_smallTree1
  refine ⟨r₁, r₂, r₃, h01, h11, h12, h23, h43, h36, ?_⟩
  let cub : ℝ[X] := Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 2
  have hcub_mon : cub.Monic := by
    have hlow : (7 * Polynomial.X ^ 2 - 10 * Polynomial.X + 2 : ℝ[X]).degree < (3 : WithBot ℕ) := by
      compute_degree!
    rw [show cub = Polynomial.X ^ 3 - (7 * Polynomial.X ^ 2 - 10 * Polynomial.X + 2) by
      dsimp only [cub]; ring]
    exact Polynomial.monic_X_pow_sub hlow
  have hcub_fac :
      cub = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) :=
    eq_prod_three_linear_of_monic_of_isRoot hcub_mon (by dsimp only [cub]; compute_degree!)
      (lt_trans h11 h12) (by linarith) hr₁ hr₂ hr₃
  have hmap : ((smallTree1.lapMatrix ℚ).charpoly).map (algebraMap ℚ ℝ) =
      (smallTree1.lapMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j
    simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
      adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, charpoly_lapMatrix_smallTree1]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X]
  change (Polynomial.X * (Polynomial.X - 1) ^ 3 * (Polynomial.X - 4) * cub).roots = _
  rw [hcub_fac, show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C (1 : ℝ) by simp,
    show (Polynomial.X - (4 : ℝ[X])) = Polynomial.X - Polynomial.C (4 : ℝ) by
      simp [Polynomial.C_ofNat]]
  have hX : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hX1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  have hX4 : (Polynomial.X - Polynomial.C (4 : ℝ)) ≠ 0 := (Polynomial.monic_X_sub_C (4 : ℝ)).ne_zero
  have h12_ne := mul_ne_zero (Polynomial.monic_X_sub_C r₁).ne_zero
    (Polynomial.monic_X_sub_C r₂).ne_zero
  have h123_ne := mul_ne_zero h12_ne (Polynomial.monic_X_sub_C r₃).ne_zero
  have ha := mul_ne_zero hX hX1
  have hb := mul_ne_zero ha hX4
  rw [Polynomial.roots_mul (mul_ne_zero hb h123_ne), Polynomial.roots_mul hb,
    Polynomial.roots_mul ha, Polynomial.roots_mul h123_ne, Polynomial.roots_mul h12_ne,
    Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  ext x
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_cons, Multiset.count_singleton]; ring

end Example1

/-! ### 3. Example 2: 13-Vertex Rooted Tree -/

section Example2

/-- Parent map defining the rooted tree `smallTree2` on `Fin 13` with root `12`. -/
def smallTree2Parent : Fin 13 → Option (Fin 13)
  | 0 | 1 => some 4
  | 2 | 3 | 4 => some 9
  | 5 | 6 | 7 | 8 => some 10
  | 9 | 10 | 11 => some 12
  | 12 => none

/-- Boolean adjacency predicate for `smallTree2`. -/
def smallTree2Adj (u v : Fin 13) : Bool :=
  smallTree2Parent u == some v || smallTree2Parent v == some u

/-- Symmetry of `smallTree2Adj`. -/
theorem smallTree2Adj_symm (u v : Fin 13) :
    smallTree2Adj u v = true → smallTree2Adj v u = true := by
  revert u v; decide

/-- Irreflexivity of `smallTree2Adj`. -/
theorem smallTree2Adj_irrefl (u : Fin 13) :
    ¬(smallTree2Adj u u = true) := by
  revert u; decide

/-- The 13-vertex rooted tree $T$ on `Fin 13`, with root `12` ($u_{13}$), children `9, 10, 11`
($u_{10}, u_{11}, u_{12}$); `9` having children `2, 3, 4` ($u_3, u_4, u_5$); `4` having children
`0, 1` ($u_1, u_2$); `10` having children `5, 6, 7, 8` ($u_6, u_7, u_8, u_9$); and `11` a leaf
($u_{12}$). -/
def smallTree2 : SimpleGraph (Fin 13) where
  Adj u v := smallTree2Adj u v = true
  symm := ⟨fun _ _ h ↦ smallTree2Adj_symm _ _ h⟩
  loopless := ⟨fun _ h ↦ smallTree2Adj_irrefl _ h⟩

/-- Decidability of adjacency in `smallTree2`. -/
instance instDecidableRelSmallTree2Adj : DecidableRel smallTree2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (smallTree2Adj u v = true))

/-- `smallTree2` is a tree. -/
theorem smallTree2_isTree : smallTree2.IsTree := by
  refine isTree_of_connected_and_card_edgeFinset smallTree2 (fun v ↦ ?_) (by decide)
  have h04 : smallTree2.Reachable 0 4 := Adj.reachable (by decide)
  have h49 : smallTree2.Reachable 4 9 := Adj.reachable (by decide)
  have h912 : smallTree2.Reachable 9 12 := Adj.reachable (by decide)
  have h1210 : smallTree2.Reachable 12 10 := Adj.reachable (by decide)
  have h012 : smallTree2.Reachable 0 12 := h04.trans (h49.trans h912)
  have h010 : smallTree2.Reachable 0 10 := h012.trans h1210
  fin_cases v
  · exact Reachable.refl 0
  · exact h04.trans (Adj.reachable (by decide))
  · exact h04.trans (h49.trans (Adj.reachable (by decide)))
  · exact h04.trans (h49.trans (Adj.reachable (by decide)))
  · exact h04
  · exact h010.trans (Adj.reachable (by decide))
  · exact h010.trans (Adj.reachable (by decide))
  · exact h010.trans (Adj.reachable (by decide))
  · exact h010.trans (Adj.reachable (by decide))
  · exact h04.trans h49
  · exact h010
  · exact h012.trans (Adj.reachable (by decide))
  · exact h012

private lemma smallTree2_neighborFinset_twelve :
    smallTree2.neighborFinset 12 = ({9, 10, 11} : Finset (Fin 13)) := by
  decide

private lemma smallTree2_childrenFinset_twelve :
    smallTree2_isTree.childrenFinset 12 12 = ({9, 10, 11} : Finset (Fin 13)) := by
  rw [childrenFinset_root, smallTree2_neighborFinset_twelve]

private lemma smallTree2_childrenFinset_nine :
    smallTree2_isTree.childrenFinset 12 9 = ({2, 3, 4} : Finset (Fin 13)) := by
  have h9 : smallTree2_isTree.IsChild 12 12 9 := by
    rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_twelve]; decide
  rw [childrenFinset_of_isChild smallTree2_isTree h9]; decide

private lemma smallTree2_childrenFinset_ten :
    smallTree2_isTree.childrenFinset 12 10 = ({5, 6, 7, 8} : Finset (Fin 13)) := by
  have h10 : smallTree2_isTree.IsChild 12 12 10 := by
    rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_twelve]; decide
  rw [childrenFinset_of_isChild smallTree2_isTree h10]; decide

private lemma smallTree2_childrenFinset_four :
    smallTree2_isTree.childrenFinset 12 4 = ({0, 1} : Finset (Fin 13)) := by
  have h4 : smallTree2_isTree.IsChild 12 9 4 := by
    rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_nine]; decide
  rw [childrenFinset_of_isChild smallTree2_isTree h4]; decide

private lemma smallTree2_childrenFinset_leaf {v : Fin 13}
    (hv : v ∈ ({0, 1, 2, 3, 5, 6, 7, 8, 11} : Finset (Fin 13))) :
    smallTree2_isTree.childrenFinset 12 v = ∅ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 4)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_four]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 4)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_four]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 9)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_nine]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 9)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_nine]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 10)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_ten]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 10)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_ten]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 10)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_ten]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 10)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_ten]; decide)]; decide
  · rw [childrenFinset_of_isChild smallTree2_isTree (p := 12)
      (by rw [← IsTree.mem_childrenFinset_iff, smallTree2_childrenFinset_twelve]; decide)]; decide

/-- Adjacency assigned rational function at the leaves `0, 1, 2, 3, 5, 6, 7, 8, 11` of
`smallTree2`: $\mathcal{G}(u_j, x) = x$. -/
theorem adjAssignedRatFunc_smallTree2_leaf {v : Fin 13}
    (hv : v ∈ ({0, 1, 2, 3, 5, 6, 7, 8, 11} : Finset (Fin 13))) :
    adjAssignedRatFunc smallTree2_isTree 12 ℚ v = RatFunc.X :=
  adjAssignedRatFunc_of_childrenFinset_eq_empty smallTree2_isTree 12 ℚ
    (smallTree2_childrenFinset_leaf hv)

/-- Adjacency assigned rational function at vertex `4` ($u_5$) of `smallTree2`:
$\mathcal{G}(u_5, x) = x - \frac{2}{x} = \frac{x^2 - 2}{x}$. -/
theorem adjAssignedRatFunc_smallTree2_four :
    adjAssignedRatFunc smallTree2_isTree 12 ℚ 4 = (RatFunc.X ^ 2 - 2) / RatFunc.X := by
  rw [adjAssignedRatFunc_eq, smallTree2_childrenFinset_four]
  have h01 : ({0, 1} : Finset (Fin 13)) = insert 0 {1} := rfl
  rw [h01, Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide)]
  rw [show (RatFunc.X : RatFunc ℚ) - (RatFunc.X⁻¹ + RatFunc.X⁻¹) =
    RatFunc.X - 2 * RatFunc.X⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_ne_zero (by ring)

/-- Adjacency assigned rational function at vertex `9` ($u_{10}$) of `smallTree2`:
$\mathcal{G}(u_{10}, x) = \frac{(x^2 - 1)(x^2 - 4)}{x(x^2 - 2)}$. -/
theorem adjAssignedRatFunc_smallTree2_nine :
    adjAssignedRatFunc smallTree2_isTree 12 ℚ 9 =
      ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 2 - 4)) / (RatFunc.X * (RatFunc.X ^ 2 - 2)) := by
  rw [adjAssignedRatFunc_eq, smallTree2_childrenFinset_nine]
  have h234 : ({2, 3, 4} : Finset (Fin 13)) = insert 2 (insert 3 {4}) := rfl
  rw [h234, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_four, inv_div]
  simp only [← one_div]
  refine sub_add_three_div_eq_div _ _ _ _ _ _ _ _ _
    ratFunc_X_ne_zero ratFunc_X_ne_zero ratFunc_X_sq_sub_two_ne_zero
    (mul_ne_zero ratFunc_X_ne_zero ratFunc_X_sq_sub_two_ne_zero) (by ring)

/-- Adjacency assigned rational function at vertex `10` ($u_{11}$) of `smallTree2`:
$\mathcal{G}(u_{11}, x) = x - \frac{4}{x} = \frac{x^2 - 4}{x}$. -/
theorem adjAssignedRatFunc_smallTree2_ten :
    adjAssignedRatFunc smallTree2_isTree 12 ℚ 10 = (RatFunc.X ^ 2 - 4) / RatFunc.X := by
  rw [adjAssignedRatFunc_eq, smallTree2_childrenFinset_ten]
  have h5678 : ({5, 6, 7, 8} : Finset (Fin 13)) = insert 5 (insert 6 (insert 7 {8})) := rfl
  rw [h5678, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide)]
  rw [show (RatFunc.X : RatFunc ℚ) -
    (RatFunc.X⁻¹ + (RatFunc.X⁻¹ + (RatFunc.X⁻¹ + RatFunc.X⁻¹))) =
    RatFunc.X - 4 * RatFunc.X⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_ne_zero (by ring)

/-- Adjacency assigned rational function at the root `12` ($u_{13}$) of `smallTree2`:
$\mathcal{G}(u_{13}, x) = \frac{x^6 - 8x^4 + 12x^2 - 4}{x(x^2 - 1)(x^2 - 4)}$. -/
theorem adjAssignedRatFunc_smallTree2_twelve :
    adjAssignedRatFunc smallTree2_isTree 12 ℚ 12 =
      (RatFunc.X ^ 6 - 8 * RatFunc.X ^ 4 + 12 * RatFunc.X ^ 2 - 4) /
        (RatFunc.X * (RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 2 - 4)) := by
  rw [adjAssignedRatFunc_eq, smallTree2_childrenFinset_twelve]
  have h91011 : ({9, 10, 11} : Finset (Fin 13)) = insert 9 (insert 10 {11}) := rfl
  rw [h91011, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    adjAssignedRatFunc_smallTree2_nine, adjAssignedRatFunc_smallTree2_ten,
    adjAssignedRatFunc_smallTree2_leaf (by decide), inv_div, inv_div]
  simp only [← one_div]
  refine sub_add_three_div_eq_div _ _ _ _ _ _ _ _ _
    (mul_ne_zero ratFunc_X_sq_sub_one_ne_zero ratFunc_X_sq_sub_four_ne_zero)
    ratFunc_X_sq_sub_four_ne_zero ratFunc_X_ne_zero
    (mul_ne_zero (mul_ne_zero ratFunc_X_ne_zero ratFunc_X_sq_sub_one_ne_zero)
      ratFunc_X_sq_sub_four_ne_zero) (by ring)

/-- Characteristic polynomial of the adjacency matrix of `smallTree2`:
$P(T, x) = x^5 (x^2 - 4)(x^6 - 8x^4 + 12x^2 - 4)$. -/
theorem charpoly_adjMatrix_smallTree2 :
    (smallTree2.adjMatrix ℚ).charpoly =
      Polynomial.X ^ 5 * (Polynomial.X ^ 2 - 4) *
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 - 4) := by
  apply RatFunc.algebraMap_injective ℚ
  rw [charpoly_adjMatrix_eq_prod_adjAssignedRatFunc smallTree2_isTree 12 ℚ]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  rw [adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_four,
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_leaf (by decide),
    adjAssignedRatFunc_smallTree2_nine, adjAssignedRatFunc_smallTree2_ten,
    adjAssignedRatFunc_smallTree2_leaf (by decide), adjAssignedRatFunc_smallTree2_twelve]
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  set q1 : RatFunc ℚ := RatFunc.X ^ 2 - 2
  set q2 : RatFunc ℚ := RatFunc.X ^ 2 - 1
  set q3 : RatFunc ℚ := RatFunc.X ^ 2 - 4
  set num : RatFunc ℚ := RatFunc.X ^ 6 - 8 * RatFunc.X ^ 4 + 12 * RatFunc.X ^ 2 - 4
  have h1 :
      (q1 / RatFunc.X) * ((q2 * q3) / (RatFunc.X * q1)) = (q2 * q3) / RatFunc.X ^ 2 := by
    rw [div_mul_div_comm, show q1 * (q2 * q3) = (q2 * q3) * q1 by ring,
      show RatFunc.X * (RatFunc.X * q1) = RatFunc.X ^ 2 * q1 by ring,
      mul_div_mul_right _ _ (ratFunc_X_sq_sub_two_ne_zero : q1 ≠ 0)]
  have h2 :
      ((q2 * q3) / RatFunc.X ^ 2) * ((q3 / RatFunc.X) * (num / (RatFunc.X * q2 * q3))) =
        (q3 * num) / RatFunc.X ^ 4 := by
    have hc : q2 * q3 ≠ 0 :=
      mul_ne_zero (ratFunc_X_sq_sub_one_ne_zero : q2 ≠ 0) (ratFunc_X_sq_sub_four_ne_zero : q3 ≠ 0)
    rw [div_mul_div_comm, div_mul_div_comm, show (q2 * q3) * (q3 * num) = (q3 * num) * (q2 * q3) by
      ring, show RatFunc.X ^ 2 * (RatFunc.X * (RatFunc.X * q2 * q3)) =
        RatFunc.X ^ 4 * (q2 * q3) by ring, mul_div_mul_right _ _ hc]
  have hgroup :
      (RatFunc.X : RatFunc ℚ) * (RatFunc.X * (RatFunc.X * (RatFunc.X *
        ((q1 / RatFunc.X) * (RatFunc.X * (RatFunc.X * (RatFunc.X * (RatFunc.X *
          (((q2 * q3) / (RatFunc.X * q1)) *
            ((q3 / RatFunc.X) * (RatFunc.X * (num / (RatFunc.X * q2 * q3))))))))))))) =
        RatFunc.X ^ 9 * (((q1 / RatFunc.X) * ((q2 * q3) / (RatFunc.X * q1))) *
          ((q3 / RatFunc.X) * (num / (RatFunc.X * q2 * q3)))) := by ring
  rw [hgroup, h1, h2, mul_div_assoc', div_eq_iff (pow_ne_zero 4 ratFunc_X_ne_zero)]
  dsimp only [q3, num]; ring

private lemma exists_three_roots_adjCubic_smallTree2 :
    ∃ y₁ y₂ y₃ : ℝ,
      0 < y₁ ∧ y₁ < 1 ∧ 1 < y₂ ∧ y₂ < 2 ∧ 6 < y₃ ∧ y₃ < 7 ∧
        (Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 12 * Polynomial.X - 4 : ℝ[X]).IsRoot y₁ ∧
        (Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 12 * Polynomial.X - 4 : ℝ[X]).IsRoot y₂ ∧
        (Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 12 * Polynomial.X - 4 : ℝ[X]).IsRoot y₃ := by
  let g : ℝ → ℝ := fun y ↦ y ^ 3 - 8 * y ^ 2 + 12 * y - 4
  have hg : Continuous g := by dsimp only [g]; fun_prop
  obtain ⟨y₁, hy₁_lo, hy₁_hi, hy₁⟩ := exists_root_Ioo_of_neg_pos hg (by norm_num : (0 : ℝ) ≤ 1)
    (by dsimp only [g]; norm_num) (by dsimp only [g]; norm_num)
  obtain ⟨y₂, hy₂_lo, hy₂_hi, hy₂⟩ := exists_root_Ioo_of_pos_neg hg (by norm_num : (1 : ℝ) ≤ 2)
    (by dsimp only [g]; norm_num) (by dsimp only [g]; norm_num)
  obtain ⟨y₃, hy₃_lo, hy₃_hi, hy₃⟩ := exists_root_Ioo_of_neg_pos hg (by norm_num : (6 : ℝ) ≤ 7)
    (by dsimp only [g]; norm_num) (by dsimp only [g]; norm_num)
  exact ⟨y₁, y₂, y₃, hy₁_lo, hy₁_hi, hy₂_lo, hy₂_hi, hy₃_lo, hy₃_hi,
    by simpa [Polynomial.IsRoot, g] using hy₁,
    by simpa [Polynomial.IsRoot, g] using hy₂,
    by simpa [Polynomial.IsRoot, g] using hy₃⟩

/-- The sextic polynomial $x^6 - 8x^4 + 12x^2 - 4$ has six distinct real roots
$\pm s_1, \pm s_2, \pm s_3$ with $0 < s_1 < s_2 < 2 < s_3$, all distinct from $0$ and $\pm 2$. -/
theorem exists_six_roots_adjSextic_smallTree2 :
    ∃ s₁ s₂ s₃ : ℝ,
      0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 2 ∧ 2 < s₃ ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot s₁ ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 +
          12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot (-s₁) ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot s₂ ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 +
          12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot (-s₂) ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot s₃ ∧
        (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 +
          12 * Polynomial.X ^ 2 - 4 : ℝ[X]).IsRoot (-s₃) := by
  obtain ⟨y₁, y₂, y₃, hy₁_lo, hy₁_hi, hy₂_lo, hy₂_hi, hy₃_lo, hy₃_hi, hy₁, hy₂, hy₃⟩ :=
    exists_three_roots_adjCubic_smallTree2
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨Real.sqrt y₁, Real.sqrt y₂, Real.sqrt y₃, Real.sqrt_pos.mpr hy₁_lo,
    Real.sqrt_lt_sqrt (le_of_lt hy₁_lo) (lt_trans hy₁_hi hy₂_lo),
    htwo ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith),
    htwo ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith), ?_⟩
  have hs₁ : Real.sqrt y₁ ^ 2 = y₁ := Real.sq_sqrt (le_of_lt hy₁_lo)
  have hs₂ : Real.sqrt y₂ ^ 2 = y₂ := Real.sq_sqrt (by linarith)
  have hs₃ : Real.sqrt y₃ ^ 2 = y₃ := Real.sq_sqrt (by linarith)
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hy₁ hy₂ hy₃ ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hy₁ + (Real.sqrt y₁ ^ 4 + y₁ * Real.sqrt y₁ ^ 2 + y₁ ^ 2 -
      8 * (Real.sqrt y₁ ^ 2 + y₁) + 12) * hs₁
  · linear_combination hy₁ + (Real.sqrt y₁ ^ 4 + y₁ * Real.sqrt y₁ ^ 2 + y₁ ^ 2 -
      8 * (Real.sqrt y₁ ^ 2 + y₁) + 12) * hs₁
  · linear_combination hy₂ + (Real.sqrt y₂ ^ 4 + y₂ * Real.sqrt y₂ ^ 2 + y₂ ^ 2 -
      8 * (Real.sqrt y₂ ^ 2 + y₂) + 12) * hs₂
  · linear_combination hy₂ + (Real.sqrt y₂ ^ 4 + y₂ * Real.sqrt y₂ ^ 2 + y₂ ^ 2 -
      8 * (Real.sqrt y₂ ^ 2 + y₂) + 12) * hs₂
  · linear_combination hy₃ + (Real.sqrt y₃ ^ 4 + y₃ * Real.sqrt y₃ ^ 2 + y₃ ^ 2 -
      8 * (Real.sqrt y₃ ^ 2 + y₃) + 12) * hs₃
  · linear_combination hy₃ + (Real.sqrt y₃ ^ 4 + y₃ * Real.sqrt y₃ ^ 2 + y₃ ^ 2 -
      8 * (Real.sqrt y₃ ^ 2 + y₃) + 12) * hs₃

/-- Real root multiset of `(smallTree2.adjMatrix ℝ).charpoly`: eigenvalue `0` of multiplicity `5`,
simple eigenvalues `2` and `-2`, and six additional simple real eigenvalues
$\pm s_1, \pm s_2, \pm s_3$ with $0 < s_1 < s_2 < 2 < s_3$. -/
theorem roots_charpoly_adjMatrix_smallTree2_real :
    ∃ s₁ s₂ s₃ : ℝ,
      0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 2 ∧ 2 < s₃ ∧
        ((smallTree2.adjMatrix ℝ).charpoly).roots =
          {0, 0, 0, 0, 0, 2, -2, s₁, -s₁, s₂, -s₂, s₃, -s₃} := by
  obtain ⟨y₁, y₂, y₃, hy₁_lo, hy₁_hi, hy₂_lo, hy₂_hi, hy₃_lo, hy₃_hi, hy₁, hy₂, hy₃⟩ :=
    exists_three_roots_adjCubic_smallTree2
  set s₁ : ℝ := Real.sqrt y₁
  set s₂ : ℝ := Real.sqrt y₂
  set s₃ : ℝ := Real.sqrt y₃
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨s₁, s₂, s₃, Real.sqrt_pos.mpr hy₁_lo,
    Real.sqrt_lt_sqrt (le_of_lt hy₁_lo) (lt_trans hy₁_hi hy₂_lo),
    htwo ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith),
    htwo ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith), ?_⟩
  let cub : ℝ[X] := Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 12 * Polynomial.X - 4
  have hcub_mon : cub.Monic := by
    have hlow : (8 * Polynomial.X ^ 2 - 12 * Polynomial.X + 4 : ℝ[X]).degree < (3 : WithBot ℕ) := by
      compute_degree!
    rw [show cub = Polynomial.X ^ 3 - (8 * Polynomial.X ^ 2 - 12 * Polynomial.X + 4) by
      dsimp only [cub]; ring]
    exact Polynomial.monic_X_pow_sub hlow
  have hcub_fac :
      cub = (Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂) *
        (Polynomial.X - Polynomial.C y₃) :=
    eq_prod_three_linear_of_monic_of_isRoot hcub_mon (by dsimp only [cub]; compute_degree!)
      (lt_trans hy₁_hi hy₂_lo) (by linarith) hy₁ hy₂ hy₃
  have hsext_fac :
      (Polynomial.X ^ 6 - 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 - 4 : ℝ[X]) =
        (Polynomial.X - Polynomial.C s₁) * (Polynomial.X + Polynomial.C s₁) *
          (Polynomial.X - Polynomial.C s₂) * (Polynomial.X + Polynomial.C s₂) *
          (Polynomial.X - Polynomial.C s₃) * (Polynomial.X + Polynomial.C s₃) := by
    have hcomp := congrArg (fun q : ℝ[X] ↦ q.comp (Polynomial.X ^ 2)) hcub_fac
    dsimp only [cub] at hcomp
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.ofNat_comp,
      Nat.cast_ofNat] at hcomp
    rw [show ((Polynomial.X : ℝ[X]) ^ 2) ^ 3 = Polynomial.X ^ 6 by ring,
      show ((Polynomial.X : ℝ[X]) ^ 2) ^ 2 = Polynomial.X ^ 4 by ring] at hcomp
    rw [hcomp,
      show Polynomial.C y₁ = Polynomial.C s₁ * Polynomial.C s₁ by
        rw [← map_mul, show s₁ * s₁ = s₁ ^ 2 by ring, Real.sq_sqrt (le_of_lt hy₁_lo)],
      show Polynomial.C y₂ = Polynomial.C s₂ * Polynomial.C s₂ by
        rw [← map_mul, show s₂ * s₂ = s₂ ^ 2 by ring, Real.sq_sqrt (by linarith)],
      show Polynomial.C y₃ = Polynomial.C s₃ * Polynomial.C s₃ by
        rw [← map_mul, show s₃ * s₃ = s₃ ^ 2 by ring, Real.sq_sqrt (by linarith)]]
    ring
  have hmap : ((smallTree2.adjMatrix ℚ).charpoly).map (algebraMap ℚ ℝ) =
      (smallTree2.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j
    simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, charpoly_adjMatrix_smallTree2]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X]
  rw [hsext_fac, show (Polynomial.X ^ 2 - 4 : ℝ[X]) =
    (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X + Polynomial.C (2 : ℝ)) by
    simp only [map_ofNat]; ring]
  have hX5 : (Polynomial.X : ℝ[X]) ^ 5 ≠ 0 := pow_ne_zero 5 Polynomial.X_ne_zero
  have h2p : (Polynomial.X - Polynomial.C (2 : ℝ) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C (2 : ℝ)).ne_zero
  have h2m : (Polynomial.X + Polynomial.C (2 : ℝ) : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-(2 : ℝ))).ne_zero
  have hf2 : (Polynomial.X + Polynomial.C s₁ : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-s₁)).ne_zero
  have hf4 : (Polynomial.X + Polynomial.C s₂ : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-s₂)).ne_zero
  have hf6 : (Polynomial.X + Polynomial.C s₃ : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using (Polynomial.monic_X_sub_C (-s₃)).ne_zero
  have hp1 := mul_ne_zero hX5 (mul_ne_zero h2p h2m)
  have hq1 := mul_ne_zero (Polynomial.monic_X_sub_C s₁).ne_zero hf2
  have hq2 := mul_ne_zero hq1 (Polynomial.monic_X_sub_C s₂).ne_zero
  have hq3 := mul_ne_zero hq2 hf4
  have hq4 := mul_ne_zero hq3 (Polynomial.monic_X_sub_C s₃).ne_zero
  have hq5 := mul_ne_zero hq4 hf6
  rw [Polynomial.roots_mul (mul_ne_zero hp1 hq5), Polynomial.roots_mul hp1,
    Polynomial.roots_mul (mul_ne_zero h2p h2m), Polynomial.roots_mul hq5,
    Polynomial.roots_mul hq4, Polynomial.roots_mul hq3, Polynomial.roots_mul hq2,
    Polynomial.roots_mul hq1, Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
  ext x
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_cons, Multiset.count_singleton]; ring

/-- Laplacian assigned rational function at the leaves `0, 1, 2, 3, 5, 6, 7, 8, 11` of
`smallTree2`: $\mathcal{H}(u_j, x) = x - 1$. -/
theorem lapAssignedRatFunc_smallTree2_leaf {v : Fin 13}
    (hv : v ∈ ({0, 1, 2, 3, 5, 6, 7, 8, 11} : Finset (Fin 13))) :
    lapAssignedRatFunc smallTree2_isTree 12 ℚ v = RatFunc.X - 1 := by
  rw [lapAssignedRatFunc_of_childrenFinset_eq_empty smallTree2_isTree 12 ℚ
    (smallTree2_childrenFinset_leaf hv)]
  have hdeg : smallTree2.degree v = 1 := by
    rw [← smallTree2.card_neighborFinset_eq_degree]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hdeg]; norm_num

/-- Laplacian assigned rational function at vertex `4` ($u_5$) of `smallTree2`:
$\mathcal{H}(u_5, x) = x - 3 - \frac{2}{x - 1} = \frac{x^2 - 4x + 1}{x - 1}$. -/
theorem lapAssignedRatFunc_smallTree2_four :
    lapAssignedRatFunc smallTree2_isTree 12 ℚ 4 =
      (RatFunc.X ^ 2 - 4 * RatFunc.X + 1) / (RatFunc.X - 1) := by
  rw [lapAssignedRatFunc_eq, smallTree2_childrenFinset_four]
  have hdeg : smallTree2.degree 4 = 3 := by
    rw [← smallTree2.card_neighborFinset_eq_degree]; decide
  have h01 : ({0, 1} : Finset (Fin 13)) = insert 0 {1} := rfl
  rw [hdeg, h01, Finset.sum_insert (by decide), Finset.sum_singleton,
    lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide)]; norm_num
  rw [show (RatFunc.X : RatFunc ℚ) - 3 - ((RatFunc.X - 1)⁻¹ + (RatFunc.X - 1)⁻¹) =
    (RatFunc.X - 3) - 2 * (RatFunc.X - 1)⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_sub_one_ne_zero (by ring)

/-- Laplacian assigned rational function at vertex `9` ($u_{10}$) of `smallTree2`:
$\mathcal{H}(u_{10}, x) = \frac{x^4 - 9x^3 + 22x^2 - 11x + 1}{(x - 1)(x^2 - 4x + 1)}$. -/
theorem lapAssignedRatFunc_smallTree2_nine :
    lapAssignedRatFunc smallTree2_isTree 12 ℚ 9 =
      (RatFunc.X ^ 4 - 9 * RatFunc.X ^ 3 + 22 * RatFunc.X ^ 2 - 11 * RatFunc.X + 1) /
        ((RatFunc.X - 1) * (RatFunc.X ^ 2 - 4 * RatFunc.X + 1)) := by
  rw [lapAssignedRatFunc_eq, smallTree2_childrenFinset_nine]
  have hdeg : smallTree2.degree 9 = 4 := by
    rw [← smallTree2.card_neighborFinset_eq_degree]; decide
  have h234 : ({2, 3, 4} : Finset (Fin 13)) = insert 2 (insert 3 {4}) := rfl
  rw [hdeg, h234, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_four,
    inv_div]; norm_num
  rw [inv_eq_one_div (RatFunc.X - 1)]
  refine sub_add_three_div_eq_div _ _ _ _ _ _ _ _ _
    ratFunc_X_sub_one_ne_zero ratFunc_X_sub_one_ne_zero ratFunc_lapDenom1_ne_zero
    (mul_ne_zero ratFunc_X_sub_one_ne_zero ratFunc_lapDenom1_ne_zero) (by ring)

/-- Laplacian assigned rational function at vertex `10` ($u_{11}$) of `smallTree2`:
$\mathcal{H}(u_{11}, x) = x - 5 - \frac{4}{x - 1} = \frac{x^2 - 6x + 1}{x - 1}$. -/
theorem lapAssignedRatFunc_smallTree2_ten :
    lapAssignedRatFunc smallTree2_isTree 12 ℚ 10 =
      (RatFunc.X ^ 2 - 6 * RatFunc.X + 1) / (RatFunc.X - 1) := by
  rw [lapAssignedRatFunc_eq, smallTree2_childrenFinset_ten]
  have hdeg : smallTree2.degree 10 = 5 := by
    rw [← smallTree2.card_neighborFinset_eq_degree]; decide
  have h5678 : ({5, 6, 7, 8} : Finset (Fin 13)) = insert 5 (insert 6 (insert 7 {8})) := rfl
  rw [hdeg, h5678, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide)]; norm_num
  rw [show (RatFunc.X : RatFunc ℚ) - 5 -
    ((RatFunc.X - 1)⁻¹ + ((RatFunc.X - 1)⁻¹ + ((RatFunc.X - 1)⁻¹ + (RatFunc.X - 1)⁻¹))) =
    (RatFunc.X - 5) - 4 * (RatFunc.X - 1)⁻¹ by ring]
  exact sub_mul_inv_eq_div _ _ _ _ ratFunc_X_sub_one_ne_zero (by ring)

/-- Laplacian assigned rational function at the root `12` ($u_{13}$) of `smallTree2`:
$\mathcal{H}(u_{13}, x) =
\frac{x^8 - 19x^7 + 137x^6 - 467x^5 + 763x^4 - 541x^3 + 155x^2 - 13x}
{(x - 1)(x^2 - 6x + 1)(x^4 - 9x^3 + 22x^2 - 11x + 1)}$. -/
theorem lapAssignedRatFunc_smallTree2_twelve :
    lapAssignedRatFunc smallTree2_isTree 12 ℚ 12 =
      (RatFunc.X ^ 8 - 19 * RatFunc.X ^ 7 + 137 * RatFunc.X ^ 6 - 467 * RatFunc.X ^ 5 +
        763 * RatFunc.X ^ 4 - 541 * RatFunc.X ^ 3 + 155 * RatFunc.X ^ 2 - 13 * RatFunc.X) /
        ((RatFunc.X - 1) * (RatFunc.X ^ 2 - 6 * RatFunc.X + 1) *
          (RatFunc.X ^ 4 - 9 * RatFunc.X ^ 3 + 22 * RatFunc.X ^ 2 - 11 * RatFunc.X + 1)) := by
  rw [lapAssignedRatFunc_eq, smallTree2_childrenFinset_twelve]
  have hdeg : smallTree2.degree 12 = 3 := by
    rw [← smallTree2.card_neighborFinset_eq_degree, smallTree2_neighborFinset_twelve]; decide
  have h91011 : ({9, 10, 11} : Finset (Fin 13)) = insert 9 (insert 10 {11}) := rfl
  rw [hdeg, h91011, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, lapAssignedRatFunc_smallTree2_nine, lapAssignedRatFunc_smallTree2_ten,
    lapAssignedRatFunc_smallTree2_leaf (by decide), inv_div, inv_div]; norm_num
  rw [inv_eq_one_div (RatFunc.X - 1)]
  refine sub_add_three_div_eq_div _ _ _ _ _ _ _ _ _
    ratFunc_lapDenom4_ne_zero ratFunc_lapDenom3_ne_zero ratFunc_X_sub_one_ne_zero
    (mul_ne_zero (mul_ne_zero ratFunc_X_sub_one_ne_zero ratFunc_lapDenom3_ne_zero)
      ratFunc_lapDenom4_ne_zero) (by ring)

/-- Characteristic polynomial of the Laplacian matrix of `smallTree2`:
$Q(T, x) = x(x - 1)^5 (x^7 - 19x^6 + 137x^5 - 467x^4 + 763x^3 - 541x^2 + 155x - 13)$. -/
theorem charpoly_lapMatrix_smallTree2 :
    (smallTree2.lapMatrix ℚ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ 5 *
        (Polynomial.X ^ 7 - 19 * Polynomial.X ^ 6 + 137 * Polynomial.X ^ 5 -
          467 * Polynomial.X ^ 4 + 763 * Polynomial.X ^ 3 - 541 * Polynomial.X ^ 2 +
          155 * Polynomial.X - 13) := by
  apply RatFunc.algebraMap_injective ℚ
  rw [charpoly_lapMatrix_eq_prod_lapAssignedRatFunc smallTree2_isTree 12 ℚ]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  rw [lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_four,
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_leaf (by decide),
    lapAssignedRatFunc_smallTree2_nine, lapAssignedRatFunc_smallTree2_ten,
    lapAssignedRatFunc_smallTree2_leaf (by decide), lapAssignedRatFunc_smallTree2_twelve]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, RatFunc.algebraMap_X]
  set p1 : RatFunc ℚ := RatFunc.X ^ 2 - 4 * RatFunc.X + 1
  set p2 : RatFunc ℚ := RatFunc.X ^ 4 - 9 * RatFunc.X ^ 3 + 22 * RatFunc.X ^ 2 - 11 * RatFunc.X + 1
  set p3 : RatFunc ℚ := RatFunc.X ^ 2 - 6 * RatFunc.X + 1
  set num : RatFunc ℚ :=
    RatFunc.X ^ 8 - 19 * RatFunc.X ^ 7 + 137 * RatFunc.X ^ 6 - 467 * RatFunc.X ^ 5 +
      763 * RatFunc.X ^ 4 - 541 * RatFunc.X ^ 3 + 155 * RatFunc.X ^ 2 - 13 * RatFunc.X
  have h1 :
      (p1 / (RatFunc.X - 1)) * (p2 / ((RatFunc.X - 1) * p1)) = p2 / (RatFunc.X - 1) ^ 2 := by
    rw [div_mul_div_comm, show p1 * p2 = p2 * p1 by ring,
      show (RatFunc.X - 1) * ((RatFunc.X - 1) * p1) = (RatFunc.X - 1) ^ 2 * p1 by ring,
      mul_div_mul_right _ _ (ratFunc_lapDenom1_ne_zero : p1 ≠ 0)]
  have h2 :
      (p2 / (RatFunc.X - 1) ^ 2) *
        ((p3 / (RatFunc.X - 1)) * (num / ((RatFunc.X - 1) * p3 * p2))) =
        num / (RatFunc.X - 1) ^ 4 := by
    have hc : p3 * p2 ≠ 0 :=
      mul_ne_zero (ratFunc_lapDenom3_ne_zero : p3 ≠ 0) (ratFunc_lapDenom4_ne_zero : p2 ≠ 0)
    rw [div_mul_div_comm, div_mul_div_comm, show p2 * (p3 * num) = num * (p3 * p2) by ring,
      show (RatFunc.X - 1) ^ 2 * ((RatFunc.X - 1) * ((RatFunc.X - 1) * p3 * p2)) =
        (RatFunc.X - 1) ^ 4 * (p3 * p2) by ring, mul_div_mul_right _ _ hc]
  have hgroup :
      ((RatFunc.X : RatFunc ℚ) - 1) * ((RatFunc.X - 1) * ((RatFunc.X - 1) * ((RatFunc.X - 1) *
        ((p1 / (RatFunc.X - 1)) *
          ((RatFunc.X - 1) * ((RatFunc.X - 1) * ((RatFunc.X - 1) * ((RatFunc.X - 1) *
            ((p2 / ((RatFunc.X - 1) * p1)) *
              ((p3 / (RatFunc.X - 1)) * ((RatFunc.X - 1) *
                (num / ((RatFunc.X - 1) * p3 * p2))))))))))))) =
        (RatFunc.X - 1) ^ 9 *
          (((p1 / (RatFunc.X - 1)) * (p2 / ((RatFunc.X - 1) * p1))) *
            ((p3 / (RatFunc.X - 1)) * (num / ((RatFunc.X - 1) * p3 * p2)))) := by ring
  rw [hgroup, h1, h2, mul_div_assoc', div_eq_iff (pow_ne_zero 4 ratFunc_X_sub_one_ne_zero)]
  dsimp only [num]; ring

private lemma charpoly_lapMatrix_smallTree2_real :
    (smallTree2.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ 5 *
        (Polynomial.X ^ 7 - 19 * Polynomial.X ^ 6 + 137 * Polynomial.X ^ 5 -
          467 * Polynomial.X ^ 4 + 763 * Polynomial.X ^ 3 - 541 * Polynomial.X ^ 2 +
          155 * Polynomial.X - 13) := by
  have hmap : ((smallTree2.lapMatrix ℚ).charpoly).map (algebraMap ℚ ℝ) =
      (smallTree2.lapMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j
    simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
      adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, charpoly_lapMatrix_smallTree2]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X]

private lemma rootMultiplicity_pow_X_sub_C (a : ℝ) :
    ∀ n : ℕ, ((Polynomial.X - Polynomial.C a) ^ n).rootMultiplicity a = n
  | 0 => Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
  | n + 1 => by
    have hne : (Polynomial.X - Polynomial.C a) ^ n * (Polynomial.X - Polynomial.C a) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (Polynomial.monic_X_sub_C a).ne_zero)
        (Polynomial.monic_X_sub_C a).ne_zero
    rw [pow_succ, Polynomial.rootMultiplicity_mul hne, rootMultiplicity_pow_X_sub_C a n,
      Polynomial.rootMultiplicity_X_sub_C]
    simp

/-- The eigenvalue `0` is a simple root of `(smallTree2.lapMatrix ℝ).charpoly`. -/
theorem rootMultiplicity_charpoly_lapMatrix_smallTree2_zero :
    ((smallTree2.lapMatrix ℝ).charpoly).rootMultiplicity 0 = 1 := by
  rw [charpoly_lapMatrix_smallTree2_real]
  set sep : ℝ[X] :=
    Polynomial.X ^ 7 - 19 * Polynomial.X ^ 6 + 137 * Polynomial.X ^ 5 -
      467 * Polynomial.X ^ 4 + 763 * Polynomial.X ^ 3 - 541 * Polynomial.X ^ 2 +
      155 * Polynomial.X - 13
  have hsep0 : ¬ sep.IsRoot 0 := by norm_num [sep, Polynomial.IsRoot]
  have hsep_ne : sep ≠ 0 := fun h ↦ hsep0 (by simp [h, Polynomial.IsRoot])
  have hX1_0 : ¬ ((Polynomial.X - 1 : ℝ[X]) ^ 5).IsRoot 0 := by
    norm_num [Polynomial.IsRoot]
  have hX1_ne : (Polynomial.X - 1 : ℝ[X]) ^ 5 ≠ 0 :=
    fun h ↦ hX1_0 (by simp [h, Polynomial.IsRoot])
  have hX_ne : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hX_ne hX1_ne) hsep_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hX_ne hX1_ne),
    Polynomial.rootMultiplicity_eq_zero hX1_0, Polynomial.rootMultiplicity_eq_zero hsep0,
    show (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C (0 : ℝ) by simp,
    Polynomial.rootMultiplicity_X_sub_C]
  simp

/-- The eigenvalue `1` has multiplicity `5` in `(smallTree2.lapMatrix ℝ).charpoly`. -/
theorem rootMultiplicity_charpoly_lapMatrix_smallTree2_one :
    ((smallTree2.lapMatrix ℝ).charpoly).rootMultiplicity 1 = 5 := by
  rw [charpoly_lapMatrix_smallTree2_real]
  set sep : ℝ[X] :=
    Polynomial.X ^ 7 - 19 * Polynomial.X ^ 6 + 137 * Polynomial.X ^ 5 -
      467 * Polynomial.X ^ 4 + 763 * Polynomial.X ^ 3 - 541 * Polynomial.X ^ 2 +
      155 * Polynomial.X - 13
  have hsep1 : ¬ sep.IsRoot 1 := by norm_num [sep, Polynomial.IsRoot]
  have hsep_ne : sep ≠ 0 := fun h ↦ hsep1 (by simp [h, Polynomial.IsRoot])
  have hX_1 : ¬ (Polynomial.X : ℝ[X]).IsRoot 1 := by norm_num [Polynomial.IsRoot]
  have hX_ne : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hX1_eq : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C (1 : ℝ) := by simp
  have hX1_ne : (Polynomial.X - 1 : ℝ[X]) ^ 5 ≠ 0 := by
    rw [hX1_eq]; exact pow_ne_zero 5 (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hX_ne hX1_ne) hsep_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hX_ne hX1_ne),
    Polynomial.rootMultiplicity_eq_zero hX_1, Polynomial.rootMultiplicity_eq_zero hsep1,
    hX1_eq, rootMultiplicity_pow_X_sub_C (1 : ℝ) 5]

end Example2

end Papers.arxiv_2203_00090
