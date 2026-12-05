module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07231.AnalyticCenterMeasures
public import Papers.arxiv_2212_07231.Examples

/-!
# Genuine-MIP Counterexamples, Exact Polyhedral Geometry, and Sparse Cut Weakening

Concrete two-dimensional mixed-integer linear programming instances and exact Euclidean geometry
calculations complementing the general theory of cutting plane selection measures:

- A genuine two-variable 0-1 MIP counterexample demonstrating that analytic directed cutoff
  distance `analyticDcd` is not dominance-consistent in general.
- Genuine two-variable MIP instantiations of the LP-infeasible projection counterexample, the
  dual-degeneracy counterexample for classical efficacy versus analytic and multiple-LP efficacy,
  and both the literal and dual-bound-gain forms of the expected improvement counterexample.
- Exact coordinates and Euclidean and directed cutoff distances for an illustrative two-dimensional
  cut and optimal face configuration.
- Sparse cut weakening on nonnegative feasible sets, showing that zeroing out a subset of
  nonnegative cut coefficients strictly reduces cut density while preserving validity and yielding
  a dominated cut.

## Main declarations

- `analyticDcd_not_dominanceConsistent_counterexample`: genuine 0-1 MIP instance on $[0, 1]^2$ with
  $4x_0 + x_1 \ge 2$ where cut $(B) : x_0 \ge 1$ dominates $(A) : 3x_0 - x_1 \ge 2$, yet
  $\mathtt{analyticDcd}(B, x^{LP}) < \mathtt{analyticDcd}(A, x^{LP})$.
- `infeasibleProjection_mip_counterexample`: genuine MIP instance where `orthProj` onto the
  dominating cut $(B)$ leaves `lpRelaxSet` and $\mathtt{eff}(B, x^{LP}) < \mathtt{eff}(A, x^{LP})$.
- `dualDegeneracy_mip_counterexample`: symmetric genuine MIP instance with optimal face
  $[0, 2] \times \{1/2\}$ and analytic center $\mathbf{x}^F = (1, 1/2)$ where $\mathtt{eff}$ at
  $x^{LP}_2 = (2, 1/2)$ prefers $(A)$ over $(B)$, while `analyticEff`, `avgEff`, and `minEff`
  all prefer $(B)$.
- `expImprov_literal_not_dominanceConsistent` and `expImprov_dualBoundGain_mip_counterexample`:
  dominance-consistency failure for both raw `expImprov` and minimization dual-bound gain
  `-expImprov` on a genuine MIP instance with LP-feasible orthogonal projections.
- `figure1_exact_geometry`: exact coordinates and distances for an illustrative two-dimensional
  optimal face and cutting plane configuration.
- `weaken_dense_cut_of_nonneg`: dropping nonnegative cut coefficients decreases `cutDens`,
  preserves `ValidHalfspaceIneq` on nonnegative sets, and produces a dominated cut.
-/

public section

open Set Filter PaperLib
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

section Helpers

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 :=
  Fin.sum_univ_two _

private lemma dotProduct_cons2_vec (a b : ℝ) (v : Fin 2 → ℝ) :
    (![a, b] : Fin 2 → ℝ) ⬝ᵥ v = a * v 0 + b * v 1 := by
  rw [dotProduct_fin2]; simp

private lemma mulVec_fin1_fin2 (A : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ x) 0 = A 0 0 * x 0 + A 0 1 * x 1 := dotProduct_fin2 (A 0) x

private lemma mulVec_fin2_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 := dotProduct_fin2 (A i) x

private lemma eucNorm_fin2 (u : Fin 2 → ℝ) : eucNorm u = Real.sqrt (u 0 * u 0 + u 1 * u 1) := by
  rw [eucNorm_eq_sqrt_dotProduct, dotProduct_fin2]

private lemma mem_lpRelaxSet_fin1_fin2 {A : Matrix (Fin 1) (Fin 2) ℝ} {b : Fin 1 → ℝ}
    {l u : Fin 2 → ℝ} (x : Fin 2 → ℝ) (hA : A 0 0 * x 0 + A 0 1 * x 1 ≤ b 0)
    (hl0 : l 0 ≤ x 0) (hl1 : l 1 ≤ x 1) (hu0 : x 0 ≤ u 0) (hu1 : x 1 ≤ u 1) :
    x ∈ lpRelaxSet A b l u := by
  rw [mem_lpRelaxSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · obtain rfl := Fin.eq_zero i; rw [mulVec_fin1_fin2]; exact hA
  · fin_cases j <;> assumption
  · fin_cases j <;> assumption

private lemma mem_lpRelaxSet_fin2_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ}
    {l u : Fin 2 → ℝ} (x : Fin 2 → ℝ)
    (hA0 : A 0 0 * x 0 + A 0 1 * x 1 ≤ b 0) (hA1 : A 1 0 * x 0 + A 1 1 * x 1 ≤ b 1)
    (hl0 : l 0 ≤ x 0) (hl1 : l 1 ≤ x 1) (hu0 : x 0 ≤ u 0) (hu1 : x 1 ≤ u 1) :
    x ∈ lpRelaxSet A b l u := by
  rw [mem_lpRelaxSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> rw [mulVec_fin2_fin2] <;> assumption
  · fin_cases j <;> assumption
  · fin_cases j <;> assumption

private lemma mem_mipFeasibleSet_fin2 {m : Type*} {A : Matrix m (Fin 2) ℝ} {b : m → ℝ}
    {l u x : Fin 2 → ℝ} (hrel : x ∈ lpRelaxSet A b l u)
    (hz0 : ∃ z : ℤ, (z : ℝ) = x 0) (hz1 : ∃ z : ℤ, (z : ℝ) = x 1) :
    x ∈ mipFeasibleSet A b l u Set.univ := by
  refine ⟨hrel, fun j _ ↦ ?_⟩; fin_cases j <;> assumption

private lemma isMIPCut_fin2_of_all {m : Type*} {A : Matrix m (Fin 2) ℝ} {b : m → ℝ}
    {l u α xLP : Fin 2 → ℝ} {β : ℝ}
    (hvalid : ∀ y ∈ mipFeasibleSet A b l u Set.univ, α ⬝ᵥ y ≤ β)
    (hxLP : xLP ∈ lpRelaxSet A b l u) (hcut : β < α ⬝ᵥ xLP) :
    IsMIPCut A b l u Set.univ α β := ⟨⟨hvalid⟩, xLP, hxLP, hcut⟩

private lemma cutDominates_fin2 {P : Set (Fin 2 → ℝ)} {αB αA : Fin 2 → ℝ} {βB βA : ℝ}
    (zWit : Fin 2 → ℝ) (hall : ∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z)
    (hz : zWit ∈ P) (hB : βB < αB ⬝ᵥ zWit) (hA : αA ⬝ᵥ zWit ≤ βA) :
    CutDominates P αB βB αA βA := ⟨hall, zWit, hz, hB, not_lt.mpr hA⟩

private lemma int_ge_one_of_pos {x : ℝ} (hint : ∃ z : ℤ, (z : ℝ) = x) (hpos : 0 < x) : 1 ≤ x := by
  obtain ⟨z, rfl⟩ := hint
  have hz : (1 : ℤ) ≤ z := by
    by_contra hlt; push Not at hlt
    have hle0 : (z : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
    linarith
  exact_mod_cast hz

private lemma not_isDominanceConsistent_of_pair {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} {d : (n → ℝ) × ℝ → (n → ℝ) → ℝ} {x : n → ℝ}
    {αA αB : n → ℝ} {βA βB : ℝ}
    (hlt : d (αB, βB) x < d (αA, βA) x) (hdom : CutDominates P αB βB αA βA) :
    ¬ IsDominanceConsistent P d x {(αA, βA), (αB, βB)} :=
  fun hcons ↦ hcons (αA, βA) (by simp) (αB, βB) (by simp) hlt hdom

end Helpers

section CounterexampleAnalyticDcd

private lemma polyCenter_analyticDcd_ex_bounds :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -4 else -1
    let b : Fin 1 → ℝ := fun _ ↦ -2; let l : Fin 2 → ℝ := 0; let u : Fin 2 → ℝ := fun _ ↦ 1
    let x := polyCenter A b l u
    1 / 2 < x 0 ∧ 7 / 10 < x 0 ∧ 1 / 2 < x 1 ∧ x 1 < 3 / 5 ∧ 2 * x 0 - x 1 < 1 := by
  intro A b l u x
  have hstrict_pt :
      (![3 / 4, 1 / 2] : Fin 2 → ℝ) ∈
        Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u) := by
    rw [mem_polyhedronStrictInterior_fullLP_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain rfl := Fin.eq_zero i; rw [mulVec_fin1_fin2]; simp [A, b]; norm_num
    · fin_cases j <;> simp [l, u] <;> norm_num
  have hbdd : Bornology.IsBounded ((fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u)) := by
    rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u
  have hx_ac : Optimization.IsAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u) x := by
    change Optimization.IsAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u) (polyCenter A b l u)
    rw [polyCenter_eq_analyticCenter ⟨_, hstrict_pt⟩]
    exact Optimization.analyticCenter_spec ⟨_, hstrict_pt⟩ hbdd
  obtain ⟨hx_int, hgrad⟩ := Optimization.isAnalyticCenter_iff_grad_eq_zero.mp hx_ac
  obtain ⟨hxA, hxb⟩ := mem_polyhedronStrictInterior_fullLP_iff.mp hx_int
  have hxA0 : 2 < 4 * x 0 + x 1 := by
    have h0 := hxA 0; rw [mulVec_fin1_fin2] at h0; simp [A, b] at h0; linarith
  obtain ⟨hx0_pos, hx0_lt1⟩ := hxb 0; obtain ⟨hx1_pos, hx1_lt1⟩ := hxb 1
  simp only [l, u, Pi.zero_apply] at hx0_pos hx0_lt1 hx1_pos hx1_lt1
  let s : ℝ := 4 * x 0 + x 1 - 2
  have hs_pos : 0 < s := by simp only [s]; linarith
  have hAx0 : (A *ᵥ x) 0 = -4 * x 0 - x 1 := by rw [mulVec_fin1_fin2]; simp [A]; ring
  have hs_eq : -2 - (-4 * x 0 - x 1) = s := by simp only [s]; ring
  have hg0 : 1 / (1 - x 0) - 1 / x 0 - 4 / s = 0 := by
    have h0 := congrFun hgrad 0
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, fullLPRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr,
      fullLPMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl, fullLPMatrix_mulVec_inr_inr,
      fullLPMatrix_apply_inl, fullLPMatrix_apply_inr_inl, fullLPMatrix_apply_inr_inr,
      hAx0, b, l, u, Pi.zero_apply, neg_zero, sub_neg_eq_add, zero_add, hs_eq] at h0
    simp only [A, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h0; ring_nf at h0 ⊢; linarith
  have hg1 : 1 / (1 - x 1) - 1 / x 1 - 1 / s = 0 := by
    have h1 := congrFun hgrad 1
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, fullLPRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr,
      fullLPMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl, fullLPMatrix_mulVec_inr_inr,
      fullLPMatrix_apply_inl, fullLPMatrix_apply_inr_inl, fullLPMatrix_apply_inr_inr,
      hAx0, b, l, u, Pi.zero_apply, neg_zero, sub_neg_eq_add, zero_add, hs_eq] at h1
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [A, Matrix.of_apply, h01, h10, ↓reduceIte] at h1; ring_nf at h1 ⊢; linarith
  have heq0 : (2 * x 0 - 1) * s = 4 * x 0 * (1 - x 0) := by
    field_simp [hx0_pos.ne', hs_pos.ne', show 1 - x 0 ≠ 0 by linarith] at hg0; linarith
  have heq1 : (2 * x 1 - 1) * s = x 1 * (1 - x 1) := by
    field_simp [hx1_pos.ne', hs_pos.ne', show 1 - x 1 ≠ 0 by linarith] at hg1; linarith
  have hx1_gt : 1 / 2 < x 1 := by nlinarith
  have hx0_gt : 1 / 2 < x 0 := by nlinarith
  have hs_lb1 : 4 * x 0 - 3 / 2 < s := by simp only [s]; linarith
  have hx0_lt34 : x 0 < 3 / 4 := by nlinarith
  have hs_ub : s < 2 := by simp only [s]; linarith
  have hx0_gt7 : 7 / 10 < x 0 := by nlinarith
  have hs_lb2 : 13 / 10 < s := by simp only [s]; linarith
  have hx1_lt : x 1 < 3 / 5 := by nlinarith
  exact ⟨hx0_gt, hx0_gt7, hx1_gt, hx1_lt, by linarith⟩

/-- Genuine two-variable 0-1 MIP counterexample demonstrating that analytic directed cutoff
distance `analyticDcd` is not dominance-consistent in general: on $[0, 1]^2$ with
$4x_0 + x_1 \ge 2$ and $\min(x_0 + x_1)$ at $x^{LP} = (1/2, 0)$, cut $(B) : x_0 \ge 1$ dominates
cut $(A) : 3x_0 - x_1 \ge 2$ on the LP relaxation, yet
$\mathtt{analyticDcd}(B, x^{LP}) < \mathtt{analyticDcd}(A, x^{LP})$. -/
theorem analyticDcd_not_dominanceConsistent_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -4 else -1
    let b : Fin 1 → ℝ := fun _ ↦ -2; let l : Fin 2 → ℝ := 0
    let u : Fin 2 → ℝ := fun _ ↦ 1; let cObj : Fin 2 → ℝ := ![1, 1]
    let xLP : Fin 2 → ℝ := ![1 / 2, 0]; let αB : Fin 2 → ℝ := ![-1, 0]; let βB : ℝ := -1
    let αA : Fin 2 → ℝ := ![-3, 1]; let βA : ℝ := -2
    xLP ∈ lpOptimalFace A b cObj l u ∧ ![1, 0] ∈ mipFeasibleSet A b l u Set.univ ∧
      IsMIPCut A b l u Set.univ αB βB ∧ IsMIPCut A b l u Set.univ αA βA ∧
      CutDominates (lpRelaxSet A b l u) αB βB αA βA ∧
      polyCenter A b l u ∈ lpRelaxSet A b l u ∧
      analyticDcd αB βB A b l u xLP < analyticDcd αA βA A b l u xLP ∧
      ¬ IsDominanceConsistent (lpRelaxSet A b l u)
        (fun cut z ↦ analyticDcd cut.1 cut.2 A b l u z) xLP {(αA, βA), (αB, βB)} := by
  intro A b l u cObj xLP αB βB αA βA
  have hxLP_rel : xLP ∈ lpRelaxSet A b l u := by
    refine mem_lpRelaxSet_fin1_fin2 xLP ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u, xLP] <;> norm_num
  have hxLP_opt : xLP ∈ lpOptimalFace A b cObj l u := by
    refine ⟨hxLP_rel, fun y hy ↦ ?_⟩
    obtain ⟨hAy, hly, _⟩ := mem_lpRelaxSet_iff.mp hy
    have h0 := hAy 0; rw [mulVec_fin1_fin2] at h0; simp [A, b] at h0
    have hy1 : 0 ≤ y 1 := hly 1
    simp only [cObj, xLP, dotProduct_cons2_vec, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hmip_pt : (![1, 0] : Fin 2 → ℝ) ∈ mipFeasibleSet A b l u Set.univ :=
    mem_mipFeasibleSet_fin2
      (by refine mem_lpRelaxSet_fin1_fin2 _ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u]; norm_num)
      ⟨1, by simp⟩ ⟨0, by simp⟩
  have hmip_x0 : ∀ y ∈ mipFeasibleSet A b l u Set.univ, 1 ≤ y 0 := by
    intro y hy; obtain ⟨hAy, _, huy, hint⟩ := mem_mipFeasibleSet_iff.mp hy
    have h0 := hAy 0; rw [mulVec_fin1_fin2] at h0; simp [A, b] at h0
    have hy1_le : y 1 ≤ 1 := huy 1
    exact int_ge_one_of_pos (hint 0 (Set.mem_univ 0)) (by linarith)
  have hcutB : IsMIPCut A b l u Set.univ αB βB :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by have hy0 := hmip_x0 y hy; simp only [αB, βB, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αB, βB, xLP]; norm_num)
  have hcutA : IsMIPCut A b l u Set.univ αA βA :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by
        have hy0 := hmip_x0 y hy; have hy1 : y 1 ≤ 1 := (mem_mipFeasibleSet_iff.mp hy).2.2.1 1
        simp only [αA, βA, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αA, βA, xLP]; norm_num)
  have hdom : CutDominates (lpRelaxSet A b l u) αB βB αA βA :=
    cutDominates_fin2 ![3 / 4, 0]
      (fun z hz hA ↦ by
        have hz1 : z 1 ≤ 1 := (mem_lpRelaxSet_iff.mp hz).2.2 1
        simp only [αA, βA, αB, βB, dotProduct_cons2_vec] at hA ⊢; linarith)
      (by refine mem_lpRelaxSet_fin1_fin2 _ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u] <;> norm_num)
      (by simp [αB, βB]; norm_num) (by simp [αA, βA]; norm_num)
  obtain ⟨hx0_gt, hx0_gt7, hx1_gt, hx1_lt, h2x0_x1⟩ := polyCenter_analyticDcd_ex_bounds
  let x := polyCenter A b l u
  have hx_ne : x ≠ xLP := fun heq ↦ by
    have h1 := congrFun heq 1; simp only [x, xLP, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hnorm_pos : 0 < eucNorm (x - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hdcdB : analyticDcd αB βB A b l u xLP = (1 / (2 * x 0 - 1)) * eucNorm (x - xLP) := by
    rw [analyticDcd_def, dcd_eq_mul_eucNorm hx_ne]
    have hnum : αB ⬝ᵥ xLP - βB = 1 / 2 := by simp [αB, βB, xLP]; norm_num
    have hden_neg : αB ⬝ᵥ (x - xLP) < 0 := by
      simp only [αB, xLP, dotProduct_cons2_vec, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    have habs : |αB ⬝ᵥ (x - xLP)| = x 0 - 1 / 2 := by
      rw [abs_of_neg hden_neg]; simp only [αB, xLP, dotProduct_cons2_vec, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hnum, habs]; congr 1; field_simp [show 2 * x 0 - 1 ≠ 0 by linarith]
  have hdcdA :
      analyticDcd αA βA A b l u xLP = (1 / (2 * (3 * x 0 - x 1 - 3 / 2))) * eucNorm (x - xLP) := by
    rw [analyticDcd_def, dcd_eq_mul_eucNorm hx_ne]
    have hnum : αA ⬝ᵥ xLP - βA = 1 / 2 := by simp [αA, βA, xLP]; norm_num
    have hden_neg : αA ⬝ᵥ (x - xLP) < 0 := by
      simp only [αA, xLP, dotProduct_cons2_vec, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    have habs : |αA ⬝ᵥ (x - xLP)| = 3 * x 0 - x 1 - 3 / 2 := by
      rw [abs_of_neg hden_neg]; simp only [αA, xLP, dotProduct_cons2_vec, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hnum, habs]; congr 1; field_simp [show 3 * x 0 - x 1 - 3 / 2 ≠ 0 by linarith]
  have hdcd_lt : analyticDcd αB βB A b l u xLP < analyticDcd αA βA A b l u xLP := by
    rw [hdcdB, hdcdA]; exact mul_lt_mul_of_pos_right
      (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hnorm_pos
  exact ⟨hxLP_opt, hmip_pt, hcutB, hcutA, hdom, polyCenter_mem_lpRelaxSet ⟨xLP, hxLP_rel⟩,
    hdcd_lt, not_isDominanceConsistent_of_pair hdcd_lt hdom⟩

end CounterexampleAnalyticDcd

section CounterexampleMIPInfeasibleProj

/-- Genuine two-variable MIP counterexample where orthogonal projection onto the dominating cut
leaves `lpRelaxSet` and classical efficacy `eff` ranks the dominated cut strictly higher. -/
theorem infeasibleProjection_mip_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 2
    let b : Fin 1 → ℝ := fun _ ↦ 5 / 2; let l : Fin 2 → ℝ := 0
    let u : Fin 2 → ℝ := fun _ ↦ 2; let cObj : Fin 2 → ℝ := ![0, -1]
    let xLP : Fin 2 → ℝ := ![0, 5 / 4]; let αB : Fin 2 → ℝ := ![1, 2]; let βB : ℝ := 2
    let αA : Fin 2 → ℝ := ![0, 1]; let βA : ℝ := 1
    xLP ∈ lpOptimalFace A b cObj l u ∧
      ![0, 1] ∈ mipFeasibleSet A b l u Set.univ ∧
      IsMIPCut A b l u Set.univ αB βB ∧
      IsMIPCut A b l u Set.univ αA βA ∧
      CutDominates (lpRelaxSet A b l u) αB βB αA βA ∧
      orthProj αB βB xLP = ![-1 / 10, 21 / 20] ∧
      orthProj αB βB xLP ∉ lpRelaxSet A b l u ∧
      eff αB βB xLP = 1 / (2 * Real.sqrt 5) ∧
      eff αA βA xLP = 1 / 4 ∧
      eff αB βB xLP < eff αA βA xLP ∧
      ¬ IsDominanceConsistent (lpRelaxSet A b l u) (fun cut z ↦ eff cut.1 cut.2 z)
        xLP {(αA, βA), (αB, βB)} := by
  intro A b l u cObj xLP αB βB αA βA
  have hxLP_rel : xLP ∈ lpRelaxSet A b l u := by
    refine mem_lpRelaxSet_fin1_fin2 xLP ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u, xLP] <;> norm_num
  have hxLP_opt : xLP ∈ lpOptimalFace A b cObj l u := by
    refine ⟨hxLP_rel, fun y hy ↦ ?_⟩
    obtain ⟨hAy, hly, _⟩ := mem_lpRelaxSet_iff.mp hy
    have h0 := hAy 0; rw [mulVec_fin1_fin2] at h0; simp [A, b] at h0
    have hy0 : 0 ≤ y 0 := hly 0
    simp only [cObj, xLP, dotProduct_cons2_vec, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hmip_pt : (![0, 1] : Fin 2 → ℝ) ∈ mipFeasibleSet A b l u Set.univ :=
    mem_mipFeasibleSet_fin2
      (by refine mem_lpRelaxSet_fin1_fin2 _ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u]; norm_num)
      ⟨0, by simp⟩ ⟨1, by simp⟩
  have hmip_bound : ∀ y ∈ mipFeasibleSet A b l u Set.univ, y 0 + 2 * y 1 ≤ 2 := by
    intro y hy; obtain ⟨hAy, _, _, hint⟩ := mem_mipFeasibleSet_iff.mp hy
    have h0 := hAy 0; rw [mulVec_fin1_fin2] at h0
    simp only [A, b, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h0
    obtain ⟨z0, hz0⟩ := hint 0 (Set.mem_univ 0); obtain ⟨z1, hz1⟩ := hint 1 (Set.mem_univ 1)
    rw [← hz0, ← hz1] at h0 ⊢
    have hz_lt : ((z0 + 2 * z1 : ℤ) : ℝ) < 3 := by push_cast; linarith
    exact_mod_cast Int.le_of_lt_add_one (by exact_mod_cast hz_lt)
  have hcutB : IsMIPCut A b l u Set.univ αB βB :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by have hb := hmip_bound y hy; simp only [αB, βB, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αB, βB, xLP]; norm_num)
  have hcutA : IsMIPCut A b l u Set.univ αA βA :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by
        have hb := hmip_bound y hy; have hy0 : 0 ≤ y 0 := (mem_mipFeasibleSet_iff.mp hy).2.1 0
        simp only [αA, βA, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αA, βA, xLP]; norm_num)
  have hdom : CutDominates (lpRelaxSet A b l u) αB βB αA βA :=
    cutDominates_fin2 ![1 / 2, 1]
      (fun z hz hA ↦ by
        have hz0 : 0 ≤ z 0 := (mem_lpRelaxSet_iff.mp hz).2.1 0
        simp only [αA, βA, αB, βB, dotProduct_cons2_vec] at hA ⊢; linarith)
      (by refine mem_lpRelaxSet_fin1_fin2 _ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u] <;> norm_num)
      (by simp [αB, βB]) (by simp [αA, βA])
  have hproj : orthProj αB βB xLP = ![-1 / 10, 21 / 20] := by
    ext i; fin_cases i <;> simp [orthProj_def, αB, βB, xLP] <;> norm_num
  have hproj_notMem : orthProj αB βB xLP ∉ lpRelaxSet A b l u := by
    intro hmem; have h0 := (mem_lpRelaxSet_iff.mp hmem).2.1 0
    rw [hproj] at h0; simp only [l, Pi.zero_apply, Matrix.cons_val_zero] at h0; norm_num at h0
  have heffB : eff αB βB xLP = 1 / (2 * Real.sqrt 5) := by
    rw [eff_def, show eucNorm αB = Real.sqrt 5 by rw [eucNorm_fin2]; simp [αB]; norm_num]
    simp [αB, βB, xLP]; norm_num; ring
  have heffA : eff αA βA xLP = 1 / 4 := by
    rw [eff_def, show eucNorm αA = 1 by rw [eucNorm_fin2]; simp [αA]]; simp [αA, βA, xLP]; norm_num
  have heff_lt : eff αB βB xLP < eff αA βA xLP := by
    rw [heffB, heffA]; refine one_div_lt_one_div_of_lt (by norm_num) ?_
    have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hxLP_opt, hmip_pt, hcutB, hcutA, hdom, hproj, hproj_notMem, heffB, heffA, heff_lt,
    not_isDominanceConsistent_of_pair heff_lt hdom⟩

end CounterexampleMIPInfeasibleProj

section CounterexampleMIPDualDegeneracy

private lemma isIntrinsicAnalyticCenter_optFace_symm :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then -2 else 3)
    let b : Fin 2 → ℝ := ![11 / 2, 3 / 2]
    let l : Fin 2 → ℝ := ![0, 1 / 2]
    let u : Fin 2 → ℝ := ![2, 2]
    let cObj : Fin 2 → ℝ := ![0, 1]
    Optimization.IsIntrinsicAnalyticCenter (optFaceMatrix A cObj) (optFaceRhs b l u (1 / 2))
      ![1, 1 / 2] := by
  intro A b l u cObj
  let M := optFaceMatrix A cObj
  let r := optFaceRhs b l u (1 / 2)
  let xF : Fin 2 → ℝ := ![1, 1 / 2]
  have hxP : xF ∈ M.halfspacePolyhedron r := by
    rw [optFaceMatrix_halfspacePolyhedron_eq]
    refine ⟨mem_lpRelaxSet_fin2_fin2 xF ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp [A, b, xF]; norm_num
    · simp [A, b, xF]; norm_num
    · simp [l, xF]
    · simp [l, xF]
    · simp [u, xF]
    · simp [u, xF]; norm_num
    · simp only [Set.mem_ofPred_eq, cObj, xF, dotProduct_cons2_vec]; norm_num
  have hy_eq : ∀ y ∈ M.halfspacePolyhedron r, y 1 = 1 / 2 := by
    intro y hy; rw [optFaceMatrix_halfspacePolyhedron_eq] at hy
    have hdot : cObj ⬝ᵥ y = 1 / 2 := hy.2
    simp only [cObj, dotProduct_cons2_vec, zero_mul, one_mul, zero_add] at hdot; exact hdot
  let i0 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inl 0)
  let i1 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inl 1)
  let i2 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inl 0))
  let i3 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inl 1))
  let i4 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inr 0))
  have hm0 : ∀ v : Fin 2 → ℝ, (M *ᵥ v) i0 = 2 * v 0 + 3 * v 1 := fun v ↦ by
    change (A *ᵥ v) 0 = _; rw [mulVec_fin2_fin2]; simp [A]
  have hm1 : ∀ v : Fin 2 → ℝ, (M *ᵥ v) i1 = -2 * v 0 + 3 * v 1 := fun v ↦ by
    change (A *ᵥ v) 1 = _; rw [mulVec_fin2_fin2]; simp [A]
  have hnt_iff : ∀ idx, idx ∈ Optimization.nonTightRows M r ↔
      idx = i0 ∨ idx = i1 ∨ idx = i2 ∨ idx = i3 ∨ idx = i4 := by
    intro idx; rw [Optimization.mem_nonTightRows_iff]
    rcases idx with (i | k | k) | u0 | u0
    · fin_cases i
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨xF, hxP, ?_⟩⟩
        change (M *ᵥ xF) i0 < r i0; rw [hm0]; simp [i0, r, b, xF]; norm_num
      · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨xF, hxP, ?_⟩⟩
        change (M *ᵥ xF) i1 < r i1; rw [hm1]; simp [i1, r, b, xF]; norm_num
    · fin_cases k
      · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ ⟨xF, hxP, by simp [M, r, u, xF]⟩⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          fun _ ↦ ⟨xF, hxP, by simp [M, r, u, xF]; norm_num⟩⟩
    · fin_cases k
      · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr rfl))),
          fun _ ↦ ⟨xF, hxP, by simp [M, r, l, xF]⟩⟩
      · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by simp [i0, i1, i2, i3, i4] at h⟩
        have hy1 : y 1 = 1 / 2 := hy_eq y hy
        simp only [M, r, l, optFaceMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inr,
          optFaceRhs_inl, fullLPRhs_inr_inr] at hlt
        have hlt' : -y 1 < -(1 / 2 : ℝ) := hlt; linarith
    · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by simp [i0, i1, i2, i3, i4] at h⟩
      cases u0; have hy1 : y 1 = 1 / 2 := hy_eq y hy
      simp only [M, r, cObj, optFaceMatrix_mulVec_inr_inl, optFaceRhs_inr_inl,
        dotProduct_cons2_vec, zero_mul, one_mul, zero_add, hy1] at hlt; linarith
    · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by simp [i0, i1, i2, i3, i4] at h⟩
      cases u0; have hy1 : y 1 = 1 / 2 := hy_eq y hy
      simp only [M, r, cObj, optFaceMatrix_mulVec_inr_inr, optFaceRhs_inr_inr,
        dotProduct_cons2_vec, zero_mul, one_mul, zero_add, hy1] at hlt; linarith
  have hx_int : xF ∈ intrinsicInterior ℝ (M.halfspacePolyhedron r) := by
    rw [Optimization.mem_intrinsicInterior_halfspacePolyhedron_iff]
    refine ⟨hxP, fun idx hidx ↦ ?_⟩
    rcases (hnt_iff idx).mp hidx with rfl | rfl | rfl | rfl | rfl
    · rw [hm0]; simp [i0, r, b, xF]; norm_num
    · rw [hm1]; simp [i1, r, b, xF]; norm_num
    · dsimp only [i2]; simp [M, r, u, xF]
    · dsimp only [i3]; simp [M, r, u, xF]; norm_num
    · dsimp only [i4]; simp [M, r, l, xF]
  refine Optimization.isIntrinsicAnalyticCenter_of_directional_grad_zero hx_int fun y hy ↦ ?_
  have hS : Optimization.nonTightRowsFinset M r = {i0, i1, i2, i3, i4} := by
    ext idx; rw [Optimization.mem_nonTightRowsFinset_iff, hnt_iff]; simp [i0, i1, i2, i3, i4]
  have hy1 : y 1 = 1 / 2 := hy_eq y hy
  rw [hS, Finset.sum_insert (by simp [i0, i1, i2, i3, i4]),
    Finset.sum_insert (by simp [i1, i2, i3, i4]), Finset.sum_insert (by simp [i2, i3, i4]),
    Finset.sum_insert (by simp [i3, i4]), Finset.sum_singleton]
  change (1 / (r i0 - (M *ᵥ xF) i0)) * (M *ᵥ (y - xF)) i0 +
    ((1 / (r i1 - (M *ᵥ xF) i1)) * (M *ᵥ (y - xF)) i1 +
      ((1 / (r i2 - (M *ᵥ xF) i2)) * (M *ᵥ (y - xF)) i2 +
        ((1 / (r i3 - (M *ᵥ xF) i3)) * (M *ᵥ (y - xF)) i3 +
          (1 / (r i4 - (M *ᵥ xF) i4)) * (M *ᵥ (y - xF)) i4))) = 0
  rw [hm0, hm0, hm1, hm1]
  simp only [i0, i1, i2, i3, i4, M, r, optFaceMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl,
    fullLPMatrix_mulVec_inr_inr, optFaceRhs_inl, fullLPRhs_inl, fullLPRhs_inr_inl,
    fullLPRhs_inr_inr, b, l, u, xF, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_zero, hy1]
  ring

/-- Genuine symmetric two-variable MIP counterexample with dual degeneracy: the optimal face is
$[0, 2] \times \{1/2\}$ with analytic center $\mathbf{x}^F = (1, 1/2)$, classical efficacy at
$x^{LP}_2 = (2, 1/2)$ prefers $(A)$ over $(B)$, while `analyticEff`, `avgEff`, and `minEff`
all prefer $(B)$ over $(A)$. -/
theorem dualDegeneracy_mip_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then -2 else 3)
    let b : Fin 2 → ℝ := ![11 / 2, 3 / 2]; let l : Fin 2 → ℝ := ![0, 1 / 2]
    let u : Fin 2 → ℝ := ![2, 2]; let cObj : Fin 2 → ℝ := ![0, 1]
    let xLP₁ : Fin 2 → ℝ := ![0, 1 / 2]; let xLP₂ : Fin 2 → ℝ := ![2, 1 / 2]
    let xF : Fin 2 → ℝ := ![1, 1 / 2]; let S : Finset (Fin 2 → ℝ) := {xLP₁, xLP₂}
    let αB : Fin 2 → ℝ := ![0, -1]; let βB : ℝ := -1
    let αA : Fin 2 → ℝ := ![1, -1]; let βA : ℝ := 1 / 2
    xLP₁ ∈ lpOptimalFace A b cObj l u ∧ xLP₂ ∈ lpOptimalFace A b cObj l u ∧
      xF ∈ lpOptimalFace A b cObj l u ∧ ![1, 1] ∈ mipFeasibleSet A b l u Set.univ ∧
      IsMIPCut A b l u Set.univ αB βB ∧ IsMIPCut A b l u Set.univ αA βA ∧
      lpOptFaceCenter A b cObj l u = xF ∧
      eff αB βB xLP₂ = 1 / 2 ∧ eff αA βA xLP₂ = 1 / Real.sqrt 2 ∧
      eff αB βB xLP₂ < eff αA βA xLP₂ ∧
      analyticEff αA βA A b cObj l u = 0 ∧ analyticEff αB βB A b cObj l u = 1 / 2 ∧
      analyticEff αA βA A b cObj l u < analyticEff αB βB A b cObj l u ∧
      avgEff αA βA S = 0 ∧ avgEff αB βB S = 1 / 2 ∧ avgEff αA βA S < avgEff αB βB S ∧
      ∀ hS : S.Nonempty,
        minEff αA βA S hS = -1 / Real.sqrt 2 ∧ minEff αB βB S hS = 1 / 2 ∧
        minEff αA βA S hS < minEff αB βB S hS := by
  intro A b l u cObj xLP₁ xLP₂ xF S αB βB αA βA
  have hopt_of : ∀ x ∈ lpRelaxSet A b l u, x 1 = 1 / 2 → x ∈ lpOptimalFace A b cObj l u := by
    intro x hx hx1; refine ⟨hx, fun y hy ↦ ?_⟩
    have hy1 : 1 / 2 ≤ y 1 := (mem_lpRelaxSet_iff.mp hy).2.1 1
    simp only [cObj, dotProduct_cons2_vec]; linarith
  have hxLP₁_opt : xLP₁ ∈ lpOptimalFace A b cObj l u :=
    hopt_of xLP₁ (by refine mem_lpRelaxSet_fin2_fin2 xLP₁ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [A, b, l, u, xLP₁] <;> norm_num) (by simp [xLP₁])
  have hxLP₂_opt : xLP₂ ∈ lpOptimalFace A b cObj l u :=
    hopt_of xLP₂ (by refine mem_lpRelaxSet_fin2_fin2 xLP₂ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [A, b, l, u, xLP₂] <;> norm_num) (by simp [xLP₂])
  have hxF_opt : xF ∈ lpOptimalFace A b cObj l u :=
    hopt_of xF (by refine mem_lpRelaxSet_fin2_fin2 xF ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [A, b, l, u, xF] <;> norm_num) (by simp [xF])
  have hmip_pt : (![1, 1] : Fin 2 → ℝ) ∈ mipFeasibleSet A b l u Set.univ :=
    mem_mipFeasibleSet_fin2
      (by refine mem_lpRelaxSet_fin2_fin2 _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u] <;> norm_num)
      ⟨1, by simp⟩ ⟨1, by simp⟩
  have hmip_y1 : ∀ y ∈ mipFeasibleSet A b l u Set.univ, 1 ≤ y 1 := by
    intro y hy; obtain ⟨_, hly, _, hint⟩ := mem_mipFeasibleSet_iff.mp hy
    have hy1 := hly 1; simp only [l, Matrix.cons_val_one, Matrix.cons_val_zero] at hy1
    exact int_ge_one_of_pos (hint 1 (Set.mem_univ 1)) (by linarith)
  have hcutB : IsMIPCut A b l u Set.univ αB βB :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by have hy1 := hmip_y1 y hy; simp only [αB, βB, dotProduct_cons2_vec]; linarith)
      hxLP₂_opt.1 (by simp [αB, βB, xLP₂]; norm_num)
  have hcutA : IsMIPCut A b l u Set.univ αA βA :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by
        have hy1 := hmip_y1 y hy; have h0 := (mem_mipFeasibleSet_iff.mp hy).1 0
        rw [mulVec_fin2_fin2] at h0; simp [A, b] at h0
        simp only [αA, βA, dotProduct_cons2_vec]; linarith)
      hxLP₂_opt.1 (by simp [αA, βA, xLP₂]; norm_num)
  have hcenter : lpOptFaceCenter A b cObj l u = xF := by
    have hv : lpOptimalValue A b cObj l u = 1 / 2 := by
      rw [← dotProduct_eq_lpOptimalValue_of_mem_lpOptimalFace hxF_opt]; simp [cObj, xF]
    have hbdd : Bornology.IsBounded ((optFaceMatrix A cObj).halfspacePolyhedron
        (optFaceRhs b l u (lpOptimalValue A b cObj l u))) := by
      rw [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace]
      exact isBounded_lpOptimalFace A b cObj l u
    have hac : Optimization.IsIntrinsicAnalyticCenter (optFaceMatrix A cObj)
        (optFaceRhs b l u (lpOptimalValue A b cObj l u)) xF := by
      rw [hv]; exact isIntrinsicAnalyticCenter_optFace_symm
    exact (hac.eq_intrinsicAnalyticCenter hbdd).symm
  have hnormB : eucNorm αB = 1 := by rw [eucNorm_fin2]; simp [αB]
  have hnormA : eucNorm αA = Real.sqrt 2 := by rw [eucNorm_fin2]; simp [αA]; norm_num
  have heffB₁ : eff αB βB xLP₁ = 1 / 2 := by rw [eff_def, hnormB]; simp [αB, βB, xLP₁]; norm_num
  have heffB₂ : eff αB βB xLP₂ = 1 / 2 := by rw [eff_def, hnormB]; simp [αB, βB, xLP₂]; norm_num
  have heffA₁ : eff αA βA xLP₁ = -1 / Real.sqrt 2 := by
    rw [eff_def, hnormA]; simp [αA, βA, xLP₁]; norm_num
  have heffA₂ : eff αA βA xLP₂ = 1 / Real.sqrt 2 := by
    rw [eff_def, hnormA]; simp [αA, βA, xLP₂]; norm_num
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heff_lp2_lt : eff αB βB xLP₂ < eff αA βA xLP₂ := by
    rw [heffB₂, heffA₂]; exact one_div_lt_one_div_of_lt (by positivity) hsqrt2_lt2
  have haeffA : analyticEff αA βA A b cObj l u = 0 := by
    rw [analyticEff_def, hcenter, eff_def, hnormA]; simp [αA, βA, xF]; norm_num
  have haeffB : analyticEff αB βB A b cObj l u = 1 / 2 := by
    rw [analyticEff_def, hcenter, eff_def, hnormB]; simp [αB, βB, xF]; norm_num
  have haeff_lt : analyticEff αA βA A b cObj l u < analyticEff αB βB A b cObj l u := by
    rw [haeffA, haeffB]; norm_num
  have hne12 : xLP₁ ≠ xLP₂ := fun h ↦ by have h0 := congrFun h 0; simp [xLP₁, xLP₂] at h0
  have havgA : avgEff αA βA S = 0 := by
    rw [avgEff_def, Finset.sum_pair hne12, Finset.card_pair hne12, heffA₁, heffA₂]; ring
  have havgB : avgEff αB βB S = 1 / 2 := by
    rw [avgEff_def, Finset.sum_pair hne12, Finset.card_pair hne12, heffB₁, heffB₂]; norm_num
  have havg_lt : avgEff αA βA S < avgEff αB βB S := by rw [havgA, havgB]; norm_num
  refine ⟨hxLP₁_opt, hxLP₂_opt, hxF_opt, hmip_pt, hcutB, hcutA, hcenter, heffB₂, heffA₂,
    heff_lp2_lt, haeffA, haeffB, haeff_lt, havgA, havgB, havg_lt, fun hS ↦ ?_⟩
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hminA : minEff αA βA S hS = -1 / Real.sqrt 2 := by
    rw [minEff_def, Finset.inf'_insert (Finset.singleton_nonempty xLP₂), Finset.inf'_singleton,
      heffA₁, heffA₂]; exact min_eq_left ((div_le_div_iff₀ hpos2 hpos2).mpr (by nlinarith))
  have hminB : minEff αB βB S hS = 1 / 2 := by
    rw [minEff_def, Finset.inf'_insert (Finset.singleton_nonempty xLP₂), Finset.inf'_singleton,
      heffB₁, heffB₂, min_self]
  exact ⟨hminA, hminB, by rw [hminA, hminB, div_lt_div_iff₀ hpos2 (by norm_num)]; nlinarith⟩

end CounterexampleMIPDualDegeneracy

section CounterexampleMIPExpImprov

/-- Direct corollary of `expImprov_nonconsistent_counterexample` in `IsDominanceConsistent`
form on $[0, 2]^2$. -/
theorem expImprov_literal_not_dominanceConsistent :
    ¬ IsDominanceConsistent (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2))
      (fun cut z ↦ expImprov cut.1 cut.2 ![0, 1] z) ![0, 0]
      {(![-1, -1], -1), (![0, -1], -1)} := by
  obtain ⟨_, _, _, _, hdom_all, ⟨z, hzP, hB, hA⟩, _, _, hexp_lt⟩ :=
    expImprov_nonconsistent_counterexample
  have hdom : CutDominates (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2)) ![0, -1] (-1) ![-1, -1] (-1) :=
    ⟨fun w hw hAw ↦ by simpa [cutsOff_iff] using hdom_all w hw hAw,
      z, hzP, by simpa [cutsOff_iff] using hB, by simpa [not_cutsOff_iff] using hA⟩
  exact not_isDominanceConsistent_of_pair hexp_lt hdom

/-- Genuine two-variable MIP counterexample showing that minimization dual-bound improvement
`-expImprov` is not dominance-consistent even when both orthogonal projections belong to
`lpRelaxSet`. -/
theorem expImprov_dualBoundGain_mip_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := 0; let b : Fin 1 → ℝ := 0
    let l : Fin 2 → ℝ := ![0, 1 / 2]; let u : Fin 2 → ℝ := ![2, 2]
    let cObj : Fin 2 → ℝ := ![4, 1]; let xLP : Fin 2 → ℝ := ![0, 1 / 2]
    let αB : Fin 2 → ℝ := ![0, -1]; let βB : ℝ := -1
    let αA : Fin 2 → ℝ := ![-1, -1]; let βA : ℝ := -1
    xLP ∈ lpOptimalFace A b cObj l u ∧ ![0, 1] ∈ mipFeasibleSet A b l u Set.univ ∧
      IsMIPCut A b l u Set.univ αB βB ∧ IsMIPCut A b l u Set.univ αA βA ∧
      orthProj αB βB xLP ∈ lpRelaxSet A b l u ∧ orthProj αA βA xLP ∈ lpRelaxSet A b l u ∧
      CutDominates (lpRelaxSet A b l u) αB βB αA βA ∧
      -expImprov αB βB cObj xLP = 1 / 2 ∧ -expImprov αA βA cObj xLP = 5 / 4 ∧
      -expImprov αB βB cObj xLP < -expImprov αA βA cObj xLP ∧
      ¬ IsDominanceConsistent (lpRelaxSet A b l u)
        (fun cut z ↦ -expImprov cut.1 cut.2 cObj z) xLP {(αA, βA), (αB, βB)} := by
  intro A b l u cObj xLP αB βB αA βA
  have hxLP_rel : xLP ∈ lpRelaxSet A b l u :=
    mem_lpRelaxSet_fin1_fin2 xLP (by simp [A, b]) (by simp [l, xLP]) (by simp [l, xLP])
      (by simp [u, xLP]) (by simp [u, xLP]; norm_num)
  have hxLP_opt : xLP ∈ lpOptimalFace A b cObj l u := by
    refine ⟨hxLP_rel, fun y hy ↦ ?_⟩
    obtain ⟨_, hly, _⟩ := mem_lpRelaxSet_iff.mp hy
    have hy0 : 0 ≤ y 0 := hly 0; have hy1 : 1 / 2 ≤ y 1 := hly 1
    simp only [cObj, xLP, dotProduct_cons2_vec, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hmip_pt : (![0, 1] : Fin 2 → ℝ) ∈ mipFeasibleSet A b l u Set.univ :=
    mem_mipFeasibleSet_fin2
      (mem_lpRelaxSet_fin1_fin2 ![0, 1] (by simp [A, b]) (by simp [l]) (by simp [l]; norm_num)
        (by simp [u]) (by simp [u])) ⟨0, by simp⟩ ⟨1, by simp⟩
  have hmip_y1 : ∀ y ∈ mipFeasibleSet A b l u Set.univ, 1 ≤ y 1 := by
    intro y hy; obtain ⟨_, hly, _, hint⟩ := mem_mipFeasibleSet_iff.mp hy
    have hy1 := hly 1; simp only [l, Matrix.cons_val_one, Matrix.cons_val_zero] at hy1
    exact int_ge_one_of_pos (hint 1 (Set.mem_univ 1)) (by linarith)
  have hcutB : IsMIPCut A b l u Set.univ αB βB :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by have hy1 := hmip_y1 y hy; simp only [αB, βB, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αB, βB, xLP]; norm_num)
  have hcutA : IsMIPCut A b l u Set.univ αA βA :=
    isMIPCut_fin2_of_all
      (fun y hy ↦ by
        have hy1 := hmip_y1 y hy; have hy0 : 0 ≤ y 0 := (mem_mipFeasibleSet_iff.mp hy).2.1 0
        simp only [αA, βA, dotProduct_cons2_vec]; linarith)
      hxLP_rel (by simp [αA, βA, xLP]; norm_num)
  have hprojB : orthProj αB βB xLP = ![0, 1] := by
    ext i; fin_cases i <;> simp [orthProj_def, αB, βB, xLP]
  have hprojA : orthProj αA βA xLP = ![1 / 4, 3 / 4] := by
    ext i; fin_cases i <;> simp [orthProj_def, αA, βA, xLP] <;> norm_num
  have hprojB_mem : orthProj αB βB xLP ∈ lpRelaxSet A b l u := by
    rw [hprojB]; exact mipFeasibleSet_subset_lpRelaxSet A b l u Set.univ hmip_pt
  have hprojA_mem : orthProj αA βA xLP ∈ lpRelaxSet A b l u := by
    rw [hprojA]; refine mem_lpRelaxSet_fin1_fin2 _ ?_ ?_ ?_ ?_ ?_ <;> simp [A, b, l, u] <;> norm_num
  have hdom : CutDominates (lpRelaxSet A b l u) αB βB αA βA :=
    cutDominates_fin2 ![1, 1 / 2]
      (fun z hz hA ↦ by
        have hz0 : 0 ≤ z 0 := (mem_lpRelaxSet_iff.mp hz).2.1 0
        simp only [αA, βA, αB, βB, dotProduct_cons2_vec] at hA ⊢; linarith)
      (mem_lpRelaxSet_fin1_fin2 ![1, 1 / 2] (by simp [A, b]) (by simp [l]) (by simp [l])
        (by simp [u]) (by simp [u]; norm_num)) (by simp [αB, βB]; norm_num) (by simp [αA, βA])
  have hαB_ne : αB ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [αB] at h1
  have hαA_ne : αA ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [αA] at h0
  have hc_ne : cObj ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [cObj] at h0
  have hgainB : -expImprov αB βB cObj xLP = 1 / 2 := by
    rw [← dotProduct_orthProj_sub_eq_neg_expImprov hαB_ne hc_ne xLP, hprojB]; simp [cObj, xLP]
    norm_num
  have hgainA : -expImprov αA βA cObj xLP = 5 / 4 := by
    rw [← dotProduct_orthProj_sub_eq_neg_expImprov hαA_ne hc_ne xLP, hprojA]; simp [cObj, xLP]
    norm_num
  have hgain_lt : -expImprov αB βB cObj xLP < -expImprov αA βA cObj xLP := by
    rw [hgainB, hgainA]; norm_num
  exact ⟨hxLP_opt, hmip_pt, hcutB, hcutA, hprojB_mem, hprojA_mem, hdom, hgainB, hgainA,
    hgain_lt, not_isDominanceConsistent_of_pair hgain_lt hdom⟩

end CounterexampleMIPExpImprov

section Figure1Geometry

/-- Exact midpoint, orthogonal projections, directed projection, efficacy, and directed cutoff
distance values for the illustrative two-dimensional geometry with cut $2x_0 - 3x_1 \le 15/4$,
optimal vertices $x^{LP}_1 = (5/2, 0)$ and $x^{LP}_2 = (9/2, 3/2)$, midpoint $x^F = (7/2, 3/4)$,
and interior reference point $\hat{x} = (3, 3)$. -/
theorem figure1_exact_geometry :
    let α : Fin 2 → ℝ := ![2, -3]; let β : ℝ := 15 / 4
    let xLP₁ : Fin 2 → ℝ := ![5 / 2, 0]; let xLP₂ : Fin 2 → ℝ := ![9 / 2, 3 / 2]
    let xHat : Fin 2 → ℝ := ![3, 3]; let xF : Fin 2 → ℝ := ![7 / 2, 3 / 4]
    xF = (1 / 2 : ℝ) • xLP₁ + (1 / 2 : ℝ) • xLP₂ ∧ orthProj α β xLP₁ = ![30 / 13, 15 / 52] ∧
      eff α β xLP₁ = 5 / (4 * Real.sqrt 13) ∧ dirProj α β xLP₁ xHat = ![165 / 64, 15 / 32] ∧
      dcd α β xLP₁ xHat = 5 * Real.sqrt 37 / 64 ∧ orthProj α β xF = ![87 / 26, 51 / 52] ∧
      eff α β xF = 1 / Real.sqrt 13 ∧ eff α β xF < eff α β xLP₁ ∧
      eff α β xLP₁ < dcd α β xLP₁ xHat := by
  intro α β xLP₁ xLP₂ xHat xF
  have hxF_mid : xF = (1 / 2 : ℝ) • xLP₁ + (1 / 2 : ℝ) • xLP₂ := by
    ext i; fin_cases i <;> simp [xF, xLP₁, xLP₂] <;> norm_num
  have horth1 : orthProj α β xLP₁ = ![30 / 13, 15 / 52] := by
    ext i; fin_cases i <;> simp [orthProj_def, α, β, xLP₁] <;> norm_num
  have hnormα : eucNorm α = Real.sqrt 13 := by rw [eucNorm_fin2]; simp [α]; norm_num
  have heff1 : eff α β xLP₁ = 5 / (4 * Real.sqrt 13) := by
    rw [eff_def, hnormα]; simp [α, β, xLP₁]; norm_num; ring
  have hdot_lt : α ⬝ᵥ xHat < α ⬝ᵥ xLP₁ := by simp [α, xHat, xLP₁]; norm_num
  have hnorm_hat : eucNorm (xHat - xLP₁) = Real.sqrt 37 / 2 := by
    rw [eucNorm_fin2, show (xHat - xLP₁) 0 * (xHat - xLP₁) 0 +
      (xHat - xLP₁) 1 * (xHat - xLP₁) 1 = 37 / 4 by simp [xHat, xLP₁]; norm_num,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hdcd : dcd α β xLP₁ xHat = 5 * Real.sqrt 37 / 64 := by
    rw [dcd_eq_of_dotProduct_lt hdot_lt, hnorm_hat]; simp [α, β, xLP₁, xHat]; norm_num; ring
  have hdir : dirProj α β xLP₁ xHat = ![165 / 64, 15 / 32] := by
    ext i; rw [dirProj_def, hdcd, dirUnit_def, hnorm_hat]
    fin_cases i <;> simp [xLP₁, xHat] <;>
      field_simp [show Real.sqrt 37 ≠ 0 by positivity] <;> norm_num
  have horthF : orthProj α β xF = ![87 / 26, 51 / 52] := by
    ext i; fin_cases i <;> simp [orthProj_def, α, β, xF] <;> norm_num
  have heffF : eff α β xF = 1 / Real.sqrt 13 := by rw [eff_def, hnormα]; simp [α, β, xF]; norm_num
  have heff_lt : eff α β xF < eff α β xLP₁ := by
    have hpos13 : (0 : ℝ) < Real.sqrt 13 := by positivity
    rw [heffF, heff1, div_lt_div_iff₀ hpos13 (by positivity)]; linarith
  have hdcd_lt : eff α β xLP₁ < dcd α β xLP₁ xHat := by
    rw [heff1, hdcd, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hsq37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
    nlinarith [show (0 : ℝ) < Real.sqrt 13 by positivity, show (0 : ℝ) < Real.sqrt 37 by positivity]
  exact ⟨hxF_mid, horth1, heff1, hdir, hdcd, horthF, heffF, heff_lt, hdcd_lt⟩

end Figure1Geometry

section SparseCutWeakening

/-- Zeroing out nonnegative cut coefficients outside `keep : Finset n` decreases `cutDens`
(strictly whenever a nonzero entry is dropped), preserves `ValidHalfspaceIneq` on any set `P`
contained in the nonnegative orthant, and produces a cut dominated by `(α, β)` on `P` whenever the
original cut separates at least one point of `P` that the weakened cut does not separate. -/
theorem weaken_dense_cut_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P : Set (n → ℝ)) (hP : ∀ x ∈ P, (0 : n → ℝ) ≤ x)
    {α : n → ℝ} (hα : 0 ≤ α) (β : ℝ) (keep : Finset n) :
    let α' : n → ℝ := fun i ↦ if i ∈ keep then α i else 0
    cutDens α' ≤ cutDens α ∧
      ((∃ i ∉ keep, α i ≠ 0) → cutDens α' < cutDens α) ∧
      (Optimization.SplitCuts.ValidHalfspaceIneq P α β →
        Optimization.SplitCuts.ValidHalfspaceIneq P α' β) ∧
      (∀ z ∈ P, CutsOff α' β z → CutsOff α β z) ∧
      ((∃ z ∈ P, CutsOff α β z ∧ ¬ CutsOff α' β z) → CutDominates P α β α' β) := by
  classical
  intro α'
  have hsub_supp : {i : n | α' i ≠ 0} ⊆ {i : n | α i ≠ 0} := by
    intro i hi; simp only [Set.mem_ofPred_eq, α'] at hi ⊢
    split_ifs at hi with hkeep; exacts [hi, absurd rfl hi]
  have hdens_le : cutDens α' ≤ cutDens α := by
    rw [cutDens_eq_ncard, cutDens_eq_ncard]; exact Set.ncard_le_ncard hsub_supp (Set.toFinite _)
  have hdens_lt : (∃ i ∉ keep, α i ≠ 0) → cutDens α' < cutDens α := by
    rintro ⟨i, hi_not, hi_ne⟩
    have hmem : i ∈ {j : n | α j ≠ 0} := hi_ne
    have hnot_mem : i ∉ {j : n | α' j ≠ 0} := by simp [α', hi_not]
    rw [cutDens_eq_ncard, cutDens_eq_ncard]
    exact Set.ncard_lt_ncard
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub_supp, fun heq ↦ hnot_mem (heq ▸ hmem)⟩) (Set.toFinite _)
  have hdot_le : ∀ z ∈ P, α' ⬝ᵥ z ≤ α ⬝ᵥ z := fun z hz ↦
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by simp only [α']; split_ifs; exacts [le_rfl, hα i]) (hP z hz i)
  exact ⟨hdens_le, hdens_lt,
    fun hvalid ↦ ⟨fun x hx ↦ (hdot_le x hx).trans (hvalid.dotProduct_le x hx)⟩,
    fun z hz hcut ↦ hcut.trans_le (hdot_le z hz),
    fun hex ↦ ⟨fun z hz hcut ↦ hcut.trans_le (hdot_le z hz), hex⟩⟩
end SparseCutWeakening

end Papers.arxiv_2212_07231
