module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import Papers.arxiv_2206_14760.CardinalitySupport
public import Papers.arxiv_2206_14760.Defs

import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Orthogonal Box Clamping and Face-by-Face Box-Simplex Projection

Formalization of Section 3.3 (Lemma 3.6, Eq. (3.17), and Proposition 3.7, Eqs. (3.18)–(3.19)) and
Appendix A (proof of Proposition 3.7) of Kaucic, Piccotto, Sbaiz, and Valentinuz
(`arXiv:2206.14760v1`):

1. **Hyperrectangle clamping (Lemma 3.6, Eq. (3.17))**:
   `boxClamp` and its variational Euclidean optimality `isMinOn_boxClamp` over $[\vec l, \vec u]$.
2. **Face-by-face water-filling projection onto $\mathcal{B}(K^*)$ (Proposition 3.7)**:
   - `projOnFace` embedding `BoxProjection.boxSimplexProj` from `EuclideanSpace ℝ S` into
     `EuclideanSpace ℝ (Fin n)`.
   - Counterexamples `erratum_proj_beck_infeasible_Kstarstar` and
     `erratum_proj_beck_suboptimal_Kstarstar` demonstrating that restricting strictly to the single
     positive-entry face $K^{**} = \{i \in K^* : y_i > 0\}$ can either yield an empty box-simplex
     (no multiplier $\eta^* \in \mathbb{R}$ solving Eq. (3.19)) or be strictly suboptimal
     compared to dropping small positive coordinates to `0` on a sub-face $S \subsetneq K^{**}$.
   - Repaired exact projection characterization `exists_nearest_cardBoxSimplexSet_face`,
     `exists_nearest_cardBoxSimplexSet`, `projCardBoxSimplex`, and
     `proj_cardBoxSimplexSet_via_faces` realizing the Euclidean projection onto
     `cardBoxSimplexSet K l u` via the minimum-distance nonempty face $S \subseteq K$.

## Main declarations

- `Papers.arxiv_2206_14760.boxClamp`, `Papers.arxiv_2206_14760.isMinOn_boxClamp`
- `Papers.arxiv_2206_14760.projOnFace`, `Papers.arxiv_2206_14760.projCardBoxSimplex`,
  `Papers.arxiv_2206_14760.projCardBoxSimplex_mem`,
  `Papers.arxiv_2206_14760.norm_projCardBoxSimplex_sub_le`,
  `Papers.arxiv_2206_14760.projCardBoxSimplex_eq_self`
- `Papers.arxiv_2206_14760.exists_nearest_cardBoxSimplexSet_face`,
  `Papers.arxiv_2206_14760.exists_nearest_cardBoxSimplexSet`,
  `Papers.arxiv_2206_14760.proj_cardBoxSimplexSet_via_faces`
- `Papers.arxiv_2206_14760.erratum_proj_beck_infeasible_Kstarstar`,
  `Papers.arxiv_2206_14760.erratum_proj_beck_suboptimal_Kstarstar`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Section 3.3 and Appendix A:
  - Lemma 3.6, Eq. (3.17): `Papers.arxiv_2206_14760.boxClamp`,
    `Papers.arxiv_2206_14760.isMinOn_boxClamp`
  - Proposition 3.7, Eqs. (3.18)–(3.19): `Papers.arxiv_2206_14760.projOnFace`,
    `Papers.arxiv_2206_14760.projCardBoxSimplex`,
    `Papers.arxiv_2206_14760.exists_nearest_cardBoxSimplexSet_face`,
    `Papers.arxiv_2206_14760.proj_cardBoxSimplexSet_via_faces`,
    `Papers.arxiv_2206_14760.erratum_proj_beck_infeasible_Kstarstar`,
    `Papers.arxiv_2206_14760.erratum_proj_beck_suboptimal_Kstarstar`
  - See `README.md#formalization-notes` (Item 3) for statement discrepancies, compiling
    counterexamples, and repaired statements for Proposition 3.7.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_14760

section BoxProjectionLemma

variable {n : ℕ}

/-- Coordinatewise box clamping $P_{[l, u]}(y)_i = \min\{\max\{y_i, l_i\}, u_i\}$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def boxClamp (l u : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ min (max (y i) (l i)) (u i)

lemma boxClamp_def (l u : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    boxClamp l u y = WithLp.toLp 2 fun i ↦ min (max (y i) (l i)) (u i) := by rfl

@[simp, grind =]
lemma boxClamp_apply (l u : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxClamp l u y i = min (max (y i) (l i)) (u i) := by rfl

/-- When `l_i ≤ u_i` for every `i`, `boxClamp l u y` lies in the closed hyperrectangle `[l, u]`. -/
lemma boxClamp_mem {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (y : EuclideanSpace ℝ (Fin n)) :
    ∀ i, l i ≤ boxClamp l u y i ∧ boxClamp l u y i ≤ u i :=
  fun i ↦ ⟨le_min (le_max_right _ _) (hlu i), min_le_right _ _⟩

/-- `boxClamp l u` fixes every vector already inside `[l, u]`. -/
lemma boxClamp_eq_self {l u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) : boxClamp l u x = x := by
  ext i
  rw [boxClamp_apply, max_eq_left (hx i).1, min_eq_left (hx i).2]

/-- Orthogonal projection optimality of `boxClamp l u y`: whenever `l_i ≤ u_i` for all `i`,
`boxClamp l u y` minimizes `(1 / 2) * ‖x - y‖ ^ 2` over the hyperrectangle
`{x | ∀ i, l i ≤ x i ∧ x i ≤ u i}`. -/
theorem isMinOn_boxClamp {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2)
      {x | ∀ i, l i ≤ x i ∧ x i ≤ u i} (boxClamp l u y) := by
  rw [isMinOn_iff]
  intro x hx
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  simp only [PiLp.sub_apply, boxClamp_apply]
  have hxi := hx i
  rcases le_total (y i) (l i) with hyl | hyl
  · rw [max_eq_right hyl, min_eq_left (hlu i)]
    nlinarith [hxi.1]
  · rcases le_total (y i) (u i) with hyu | hyu
    · rw [max_eq_left hyl, min_eq_left hyu, sub_self, sq]
      norm_num
      exact sq_nonneg _
    · rw [max_eq_left hyl, min_eq_right hyu]
      nlinarith [hxi.2]

end BoxProjectionLemma

section PropProjBeck

variable {n : ℕ}

/-- Water-filling projection onto a fixed active box-simplex face `S : Finset (Fin n)`, embedded
into `EuclideanSpace ℝ (Fin n)` with `0` outside `S` via `BoxProjection.boxSimplexProj`. -/
@[nolint defsWithUnderscore]
noncomputable def projOnFace (S : Finset (Fin n)) (l u : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  embedSubset S (BoxProjection.boxSimplexProj (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1
    (projSubset S y))

lemma projOnFace_def (S : Finset (Fin n)) (l u : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    projOnFace S l u y =
      embedSubset S (BoxProjection.boxSimplexProj (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1
        (projSubset S y)) := by rfl

/-- On coordinates `i ∈ S`, `projOnFace S l u y i` evaluates `BoxProjection.boxSimplexProj` on `S`.
-/
lemma projOnFace_apply_of_mem {S : Finset (Fin n)} (l u : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ S) :
    projOnFace S l u y i =
      BoxProjection.boxSimplexProj (fun j : S ↦ l j.1) (fun j : S ↦ u j.1) 1
        (projSubset S y) ⟨i, hi⟩ := by
  simp [projOnFace_def, hi]

/-- Outside `S`, `projOnFace S l u y` vanishes. -/
lemma projOnFace_apply_of_notMem {S : Finset (Fin n)} (l u : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∉ S) :
    projOnFace S l u y i = 0 := by
  simp [projOnFace_def, hi]

/-- When the restricted box-simplex on `S ⊆ K` is nonempty, `projOnFace S l u y` belongs to
`cardBoxSimplexSet K l u`. -/
lemma projOnFace_mem_cardBoxSimplexSet {K S : Finset (Fin n)} (hSK : S ⊆ K) {l u : Fin n → ℝ}
    (hne : (BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1).Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) :
    projOnFace S l u y ∈ cardBoxSimplexSet K l u := by
  have hmem := BoxProjection.boxSimplexProj_mem hne (projSubset S y)
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hmem
  rw [mem_cardBoxSimplexSet_iff]
  refine ⟨fun i _ ↦ ?_, fun i hiK ↦ ?_, ?_⟩
  · by_cases hiS : i ∈ S
    · right
      simpa [projOnFace_def, hiS] using hmem.1 ⟨i, hiS⟩
    · left
      simp [projOnFace_def, hiS]
  · exact projOnFace_apply_of_notMem l u y fun h ↦ hiK (hSK h)
  · rw [projOnFace_def, sum_embedSubset, hmem.2]

/-- Variational optimality of `projOnFace S l u y` among all budget-`1` vectors supported on `S`
satisfying `l_i ≤ x_i ≤ u_i` on `S`. -/
lemma half_norm_projOnFace_sub_sq_le {S : Finset (Fin n)} {l u : Fin n → ℝ}
    (hne : (BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1).Nonempty)
    (y x : EuclideanSpace ℝ (Fin n))
    (hxS : ∀ i : S, l i.1 ≤ x i.1 ∧ x i.1 ≤ u i.1)
    (hx_off : ∀ i, i ∉ S → x i = 0)
    (hsum : ∑ i : Fin n, x i = 1) :
    (1 / 2 : ℝ) * ‖projOnFace S l u y - y‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have hx_sub : projSubset S x ∈
      BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1 := by
    rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
    refine ⟨fun i ↦ by simpa using hxS i, ?_⟩
    have hmask : maskSupport S x = x := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hx_off i hi]
    have hemb : embedSubset S (projSubset S x) = x := by
      rw [embedSubset_projSubset, hmask]
    rw [← sum_embedSubset S (projSubset S x), hemb, hsum]
  have hface := BoxProjection.half_norm_boxSimplexProj_sub_sq_le hne (projSubset S y) hx_sub
  have hdist_p : (1 / 2 : ℝ) * ‖projOnFace S l u y - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖BoxProjection.boxSimplexProj (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1
        (projSubset S y) - projSubset S y‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, y i ^ 2 := by
    classical
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hs1 : ∑ i ∈ S, (projOnFace S l u y i - y i) ^ 2 =
        ∑ j : S, (BoxProjection.boxSimplexProj (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1
          (projSubset S y) j - projSubset S y j) ^ 2 := by
      calc ∑ i ∈ S, (projOnFace S l u y i - y i) ^ 2
          = ∑ j ∈ S.attach, (BoxProjection.boxSimplexProj (fun i : S ↦ l i.1)
              (fun i : S ↦ u i.1) 1 (projSubset S y) j - projSubset S y j) ^ 2 := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, j.2, rfl⟩) (fun i hi ↦ ?_)
            simp [projOnFace_apply_of_mem, hi]
        _ = ∑ j : S, (BoxProjection.boxSimplexProj (fun i : S ↦ l i.1)
              (fun i : S ↦ u i.1) 1 (projSubset S y) j - projSubset S y j) ^ 2 := rfl
    have hs2 : ∑ i ∈ Finset.univ \ S, (projOnFace S l u y i - y i) ^ 2 =
        ∑ i ∈ Finset.univ \ S, y i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [projOnFace_apply_of_notMem l u y hni]
    simp only [PiLp.sub_apply]
    rw [hs1, hs2]
    ring
  have hdist_x : (1 / 2 : ℝ) * ‖x - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖projSubset S x - projSubset S y‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, y i ^ 2 := by
    classical
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hs1 : ∑ i ∈ S, (x i - y i) ^ 2 =
        ∑ j : S, (projSubset S x j - projSubset S y j) ^ 2 := by
      calc ∑ i ∈ S, (x i - y i) ^ 2
          = ∑ j ∈ S.attach, (projSubset S x j - projSubset S y j) ^ 2 := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, j.2, rfl⟩) (fun _ _ ↦ by simp)
        _ = ∑ j : S, (projSubset S x j - projSubset S y j) ^ 2 := rfl
    have hs2 : ∑ i ∈ Finset.univ \ S, (x i - y i) ^ 2 = ∑ i ∈ Finset.univ \ S, y i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [hx_off i hni]
    simp only [PiLp.sub_apply]
    rw [hs1, hs2]
    ring
  linarith

/-- Decomposition of `cardBoxSimplexSet K l u` into active faces `S ⊆ K`: whenever
`cardBoxSimplexSet K l u` is nonempty, there exists a nonempty face `Sstar ⊆ K` whose water-filling
projection `projOnFace Sstar l u y` minimizes Euclidean distance to `y` over the entire
semi-continuous set `cardBoxSimplexSet K l u`. -/
theorem exists_nearest_cardBoxSimplexSet_face {K : Finset (Fin n)} {l u : Fin n → ℝ}
    (hne : (cardBoxSimplexSet K l u).Nonempty) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ Sstar ⊆ K,
      (BoxProjection.boxSimplexSet (fun i : Sstar ↦ l i.1) (fun i : Sstar ↦ u i.1) 1).Nonempty ∧
      projOnFace Sstar l u y ∈ cardBoxSimplexSet K l u ∧
      (∀ x ∈ cardBoxSimplexSet K l u, ‖projOnFace Sstar l u y - y‖ ≤ ‖x - y‖) ∧
      (∀ T ⊆ K,
        (BoxProjection.boxSimplexSet (fun i : T ↦ l i.1) (fun i : T ↦ u i.1) 1).Nonempty →
        ‖projOnFace Sstar l u y - y‖ ≤ ‖projOnFace T l u y - y‖) := by
  classical
  let validFaces : Finset (Finset (Fin n)) :=
    K.powerset.filter fun S ↦
      (BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1).Nonempty
  have hvalid_ne : validFaces.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [mem_cardBoxSimplexSet_iff] at hx₀
    let S₀ : Finset (Fin n) := K.filter fun i ↦ l i ≤ x₀ i ∧ x₀ i ≤ u i
    refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
    refine ⟨projSubset S₀ x₀, ?_⟩
    rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
    refine ⟨fun i ↦ by simpa using (Finset.mem_filter.mp i.2).2, ?_⟩
    have hx₀_off : ∀ i, i ∉ S₀ → x₀ i = 0 := fun i hi ↦ by
      by_cases hiK : i ∈ K
      · have hnot : ¬ (l i ≤ x₀ i ∧ x₀ i ≤ u i) :=
          fun h ↦ hi (Finset.mem_filter.mpr ⟨hiK, h⟩)
        rcases hx₀.1 i hiK with h0 | hlu
        · exact h0
        · exact (hnot hlu).elim
      · exact hx₀.2.1 i hiK
    have hemb : embedSubset S₀ (projSubset S₀ x₀) = x₀ := by
      rw [embedSubset_projSubset]
      ext i
      by_cases hi : i ∈ S₀
      · simp [hi]
      · simp [hi, hx₀_off i hi]
    rw [← sum_embedSubset S₀ (projSubset S₀ x₀), hemb, hx₀.2.2]
  obtain ⟨Sstar, hSstar_mem, hSstar_min⟩ :=
    Finset.exists_min_image validFaces (fun S ↦ ‖projOnFace S l u y - y‖) hvalid_ne
  have hSstar_sub : Sstar ⊆ K :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hSstar_mem).1
  have hSstar_ne : (BoxProjection.boxSimplexSet (fun i : Sstar ↦ l i.1)
      (fun i : Sstar ↦ u i.1) 1).Nonempty := (Finset.mem_filter.mp hSstar_mem).2
  refine ⟨Sstar, hSstar_sub, hSstar_ne,
    projOnFace_mem_cardBoxSimplexSet hSstar_sub hSstar_ne y, fun x hx ↦ ?_, fun T hTK hTne ↦ ?_⟩
  · rw [mem_cardBoxSimplexSet_iff] at hx
    let S : Finset (Fin n) := K.filter fun i ↦ l i ≤ x i ∧ x i ≤ u i
    have hSK : S ⊆ K := Finset.filter_subset _ _
    have hx_off : ∀ i, i ∉ S → x i = 0 := fun i hi ↦ by
      by_cases hiK : i ∈ K
      · have hnot : ¬ (l i ≤ x i ∧ x i ≤ u i) := fun h ↦ hi (Finset.mem_filter.mpr ⟨hiK, h⟩)
        rcases hx.1 i hiK with h0 | hlu
        · exact h0
        · exact (hnot hlu).elim
      · exact hx.2.1 i hiK
    have hxS : ∀ i : S, l i.1 ≤ x i.1 ∧ x i.1 ≤ u i.1 := fun i ↦ (Finset.mem_filter.mp i.2).2
    have hS_ne :
        (BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1).Nonempty := by
      refine ⟨projSubset S x, ?_⟩
      rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
      refine ⟨fun i ↦ by simpa using hxS i, ?_⟩
      have hemb : embedSubset S (projSubset S x) = x := by
        rw [embedSubset_projSubset]
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, hx_off i hi]
      rw [← sum_embedSubset S (projSubset S x), hemb, hx.2.2]
    have hS_valid : S ∈ validFaces :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSK, hS_ne⟩
    have hface_le : ‖projOnFace S l u y - y‖ ≤ ‖x - y‖ := by
      have hhalf := half_norm_projOnFace_sub_sq_le hS_ne y x hxS hx_off hx.2.2
      have hsq : ‖projOnFace S l u y - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    exact (hSstar_min S hS_valid).trans hface_le
  · exact hSstar_min T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTK, hTne⟩)

/-- Existence of an exact Euclidean nearest point in `cardBoxSimplexSet K l u` whenever
`cardBoxSimplexSet K l u` is nonempty. -/
theorem exists_nearest_cardBoxSimplexSet {K : Finset (Fin n)} {l u : Fin n → ℝ}
    (hne : (cardBoxSimplexSet K l u).Nonempty) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ p ∈ cardBoxSimplexSet K l u,
      ∀ x ∈ cardBoxSimplexSet K l u, ‖p - y‖ ≤ ‖x - y‖ := by
  obtain ⟨Sstar, _, _, hmem, hmin, _⟩ := exists_nearest_cardBoxSimplexSet_face hne y
  exact ⟨projOnFace Sstar l u y, hmem, hmin⟩

/-- Nearest-point Euclidean projector onto `cardBoxSimplexSet K l u` (selecting a minimum-distance
face projection when nonempty and `0` when empty). -/
@[nolint defsWithUnderscore]
noncomputable def projCardBoxSimplex (K : Finset (Fin n)) (l u : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hne : (cardBoxSimplexSet K l u).Nonempty then
    (exists_nearest_cardBoxSimplexSet hne y).choose
  else 0

/-- Whenever `cardBoxSimplexSet K l u` is nonempty, `projCardBoxSimplex K l u y` belongs to
`cardBoxSimplexSet K l u`. -/
theorem projCardBoxSimplex_mem {K : Finset (Fin n)} {l u : Fin n → ℝ}
    (hne : (cardBoxSimplexSet K l u).Nonempty) (y : EuclideanSpace ℝ (Fin n)) :
    projCardBoxSimplex K l u y ∈ cardBoxSimplexSet K l u := by
  classical
  simp only [projCardBoxSimplex, hne, ↓reduceDIte]
  exact (exists_nearest_cardBoxSimplexSet hne y).choose_spec.1

/-- `projCardBoxSimplex K l u y` minimizes Euclidean distance `‖p - y‖` over all
`x ∈ cardBoxSimplexSet K l u`. -/
theorem norm_projCardBoxSimplex_sub_le {K : Finset (Fin n)} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cardBoxSimplexSet K l u)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖projCardBoxSimplex K l u y - y‖ ≤ ‖x - y‖ := by
  classical
  have hne : (cardBoxSimplexSet K l u).Nonempty := ⟨x, hx⟩
  simp only [projCardBoxSimplex, hne, ↓reduceDIte]
  exact (exists_nearest_cardBoxSimplexSet hne y).choose_spec.2 x hx

/-- `projCardBoxSimplex K l u` fixes every vector `x` already in `cardBoxSimplexSet K l u`. -/
theorem projCardBoxSimplex_eq_self {K : Finset (Fin n)} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cardBoxSimplexSet K l u) :
    projCardBoxSimplex K l u x = x := by
  have hle := norm_projCardBoxSimplex_sub_le hx x
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Face-level KKT water-filling characterization of `projOnFace S l u y`: for any subset `S ⊆ K`
with nonempty box-simplex, `projOnFace S l u y` lies in `cardBoxSimplexSet K l u`, its dual root
`etaStar = BoxProjection.waterFillDualRoot ...` solves `waterFillSum ... etaStar = 1`, and
`projOnFace S l u y` minimizes `‖x - y‖` over all `x ∈ cardBoxSimplexSet K l u` with active face
`S`. -/
theorem proj_cardBoxSimplexSet_via_faces {K S : Finset (Fin n)} (hSK : S ⊆ K) {l u : Fin n → ℝ}
    (hne : (BoxProjection.boxSimplexSet (fun i : S ↦ l i.1) (fun i : S ↦ u i.1) 1).Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) :
    let lS : S → ℝ := fun i ↦ l i.1
    let uS : S → ℝ := fun i ↦ u i.1
    let etaStar := BoxProjection.waterFillDualRoot lS uS (projSubset S y) 1
    projOnFace S l u y ∈ cardBoxSimplexSet K l u ∧
      BoxProjection.waterFillSum lS uS (projSubset S y) etaStar = 1 ∧
      (∀ x ∈ cardBoxSimplexSet K l u,
        (∀ i, i ∉ S → x i = 0) → (∀ i ∈ S, l i ≤ x i ∧ x i ≤ u i) →
        ‖projOnFace S l u y - y‖ ≤ ‖x - y‖) := by
  intro lS uS etaStar
  obtain ⟨hlu, hlB, hBu⟩ := BoxProjection.boxSimplexSet_nonempty_iff.mp hne
  refine ⟨projOnFace_mem_cardBoxSimplexSet hSK hne y,
    BoxProjection.waterFillSum_waterFillDualRoot hlu hlB hBu (projSubset S y),
    fun x hx h_off hS ↦ ?_⟩
  rw [mem_cardBoxSimplexSet_iff] at hx
  have hhalf := half_norm_projOnFace_sub_sq_le hne y x (fun i ↦ hS i.1 i.2) h_off hx.2.2
  have hsq : ‖projOnFace S l u y - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Witness on `EuclideanSpace ℝ (Fin 2)` with `0 < l_i < u_i ≤ 1` and nonempty
`cardBoxSimplexSet Kstar l u` where the positive-entry subset `Kstarstar = {i ∈ Kstar | 0 < y i}`
has empty `BoxProjection.boxSimplexSet` and no dual multiplier `eta : ℝ` satisfies
`waterFillSum ... eta = 1`. -/
theorem erratum_proj_beck_infeasible_Kstarstar :
    ∃ (y : EuclideanSpace ℝ (Fin 2)) (l u : Fin 2 → ℝ) (Kstar : Finset (Fin 2)),
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      (cardBoxSimplexSet Kstar l u).Nonempty ∧
      (let Kstarstar : Finset (Fin 2) := Kstar.filter fun i ↦ 0 < y i
       ¬ (BoxProjection.boxSimplexSet (fun i : Kstarstar ↦ l i.1)
            (fun i : Kstarstar ↦ u i.1) 1).Nonempty ∧
       ∀ eta : ℝ,
         BoxProjection.waterFillSum (fun i : Kstarstar ↦ l i.1)
           (fun i : Kstarstar ↦ u i.1) (projSubset Kstarstar y) eta ≠ 1) := by
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0.9, 0]
  let l : Fin 2 → ℝ := ![0.1, 0.1]
  let u : Fin 2 → ℝ := ![0.8, 0.8]
  let Kstar : Finset (Fin 2) := Finset.univ
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hne : (cardBoxSimplexSet Kstar l u).Nonempty := by
    refine ⟨!₂[0.5, 0.5], mem_cardBoxSimplexSet_iff.mpr
      ⟨fun i _ ↦ ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩⟩
    · right
      fin_cases i <;> norm_num [l, u]
    · simp [Fin.sum_univ_two]
      norm_num
  refine ⟨y, l, u, Kstar, hlu, hne, ?_⟩
  let Kstarstar : Finset (Fin 2) := Kstar.filter fun i ↦ 0 < y i
  have hKss_eq : Kstarstar = {0} := by
    ext i
    fin_cases i
    · simp [Kstarstar, Kstar, y]; norm_num
    · simp [Kstarstar, Kstar, y]
  have hsum_u : ∑ i : Kstarstar, u i.1 < 1 := by
    have h0_mem : (0 : Fin 2) ∈ Kstarstar := by simp [hKss_eq]
    have huniq : (Finset.univ : Finset Kstarstar) = {⟨0, h0_mem⟩} := by
      ext ⟨i, hi⟩
      have hi0 : i = 0 := by
        rw [hKss_eq, Finset.mem_singleton] at hi
        exact hi
      subst hi0
      simp
    rw [huniq, Finset.sum_singleton]
    norm_num [u]
  refine ⟨?_, ?_⟩
  · rw [BoxProjection.boxSimplexSet_nonempty_iff]
    rintro ⟨_, _, hle⟩
    linarith
  · intro eta heq
    rw [BoxProjection.waterFillSum_def] at heq
    have hle : ∑ i : Kstarstar, BoxProjection.waterFillVec (fun j : Kstarstar ↦ l j.1)
        (fun j : Kstarstar ↦ u j.1) (projSubset Kstarstar y) eta i ≤
          ∑ i : Kstarstar, u i.1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [BoxProjection.waterFillVec_apply]
      exact max_le (hlu i.1).2.1.le (min_le_left _ _)
    linarith

/-- Witness on `EuclideanSpace ℝ (Fin 2)` with `0 < l_i < u_i ≤ 1` where the positive-entry face
`Kstarstar = {i ∈ Kstar | 0 < y i}` has nonempty `BoxProjection.boxSimplexSet`, yet
`projOnFace Kstarstar l u y` is strictly farther from `y` than a feasible boundary portfolio
`xBest ∈ cardBoxSimplexSet Kstar l u` supported on a proper sub-face. -/
theorem erratum_proj_beck_suboptimal_Kstarstar :
    ∃ (y xBest : EuclideanSpace ℝ (Fin 2)) (l u : Fin 2 → ℝ) (Kstar : Finset (Fin 2)),
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      xBest ∈ cardBoxSimplexSet Kstar l u ∧
      (let Kstarstar : Finset (Fin 2) := Kstar.filter fun i ↦ 0 < y i
       (BoxProjection.boxSimplexSet (fun i : Kstarstar ↦ l i.1)
         (fun i : Kstarstar ↦ u i.1) 1).Nonempty ∧
       ‖xBest - y‖ < ‖projOnFace Kstarstar l u y - y‖) := by
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0.99, 0.01]
  let xBest : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let l : Fin 2 → ℝ := ![0.4, 0.4]
  let u : Fin 2 → ℝ := ![1, 1]
  let Kstar : Finset (Fin 2) := Finset.univ
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hxBest_mem : xBest ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i
      · right; norm_num [xBest, l, u]
      · left; norm_num [xBest]
    · simp [xBest, Fin.sum_univ_two]
  let Kstarstar : Finset (Fin 2) := Kstar.filter fun i ↦ 0 < y i
  have hKss_eq : Kstarstar = Finset.univ := by
    ext i
    fin_cases i <;> simp [Kstarstar, Kstar, y] <;> norm_num
  have hne_Kss : (BoxProjection.boxSimplexSet (fun i : Kstarstar ↦ l i.1)
      (fun i : Kstarstar ↦ u i.1) 1).Nonempty := by
    refine ⟨projSubset Kstarstar !₂[0.5, 0.5], ?_⟩
    rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases i with ⟨j, _⟩
      fin_cases j <;> simp [l, u] <;> norm_num
    · have hsum_all : ∑ i : Kstarstar, projSubset Kstarstar !₂[0.5, 0.5] i =
          ∑ i : Fin 2, (!₂[0.5, 0.5] : EuclideanSpace ℝ (Fin 2)) i := by
        refine (sum_embedSubset Kstarstar (projSubset Kstarstar !₂[0.5, 0.5])).symm.trans ?_
        rw [embedSubset_projSubset, hKss_eq, maskSupport_univ]
      rw [hsum_all, Fin.sum_univ_two]
      norm_num
  have hp := BoxProjection.boxSimplexProj_mem hne_Kss (projSubset Kstarstar y)
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hp
  have h1_mem : (1 : Fin 2) ∈ Kstarstar := by simp [hKss_eq]
  have hp1_ge : (2 / 5 : ℝ) ≤ projOnFace Kstarstar l u y 1 := by
    rw [projOnFace_apply_of_mem l u y h1_mem]
    exact (by norm_num [l] : (2 / 5 : ℝ) ≤ l 1).trans (hp.1 ⟨1, h1_mem⟩).1
  have hbest_sq : ‖xBest - y‖ ^ 2 < (1 / 1000 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xBest, y, Fin.sum_univ_two]
    norm_num
  have hproj_sq : (1 / 100 : ℝ) < ‖projOnFace Kstarstar l u y - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq1 : (39 / 100 : ℝ) ^ 2 ≤ (projOnFace Kstarstar l u y 1 - y 1) ^ 2 := by
      have hy1 : y 1 = (1 / 100 : ℝ) := by simp [y]; norm_num
      nlinarith
    have hsq0 : 0 ≤ (projOnFace Kstarstar l u y 0 - y 0) ^ 2 := sq_nonneg _
    simp only [PiLp.sub_apply]
    nlinarith
  have hlt_pow : (1 / 1000 : ℝ) < (1 / 100 : ℝ) := by norm_num
  have hsq_lt : ‖xBest - y‖ ^ 2 < ‖projOnFace Kstarstar l u y - y‖ ^ 2 :=
    (hbest_sq.trans hlt_pow).trans hproj_sq
  have hnorm_lt : ‖xBest - y‖ < ‖projOnFace Kstarstar l u y - y‖ := by
    nlinarith [norm_nonneg (xBest - y), norm_nonneg (projOnFace Kstarstar l u y - y)]
  exact ⟨y, xBest, l, u, Kstar, hlu, hxBest_mem, hne_Kss, hnorm_lt⟩

end PropProjBeck

end Papers.arxiv_2206_14760
