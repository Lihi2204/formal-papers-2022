module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.Defs
public import Papers.arxiv_2204_07425.KLReversed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Approximate Row-Marginal Polytope and Variational KL Reduction

This module formalizes the approximate row-marginal polytope `P(A, c)` and the variational
reductions of the alternating KL minimization problem to `D(r ‖ p)` and to the reversed KL
divergence `D(p ‖ r)` with sublinear marginal convergence from Sections 2–3 of
`matrixscaling_rev.tex` (`arXiv:2204.07425v2`) of Koyo Hayashi,
Hiroshi Hirai, and Keiya Sakabe, *"Finding Hall Blockers by Matrix Scaling"*. All declarations are
proved under standard Lean axioms.

## Main declarations & source correspondence

- `approxRowPolytope`, `approxRowPolytope_def`, `mem_approxRowPolytope_iff`,
  `approxRowPolytope_eq_colMarginSlice_image`, `approxRowPolytope_eq_stable_system` (Eqs. `(2.9)`
  and `(3.1)`, , , `matrixscaling_rev.tex:731-734,827`),
  `approxRowPolytope_eq_basePolyhedron` (Eq. `(3.3)`, ,
  `matrixscaling_rev.tex:853-856`): approximate row-marginal polytope `P(A, c)` and its
  characterizations via `colMarginSlice A c`, support-stable inequalities, and
  `basePolyhedron (neighborColWeight A c)`.
- `nonneg_of_mem_approxRowPolytope`, `sum_eq_of_mem_approxRowPolytope`, `convex_approxRowPolytope`,
  `isCompact_approxRowPolytope`, `approxRowPolytope_nonempty`,
  `rowSum_mem_approxRowPolytope_of_mem_colMarginSlice`, `approxRowPolytope_subset_polymatroid`:
  basic structural, topological, and polymatroid containment properties of `approxRowPolytope A c`.
- `extRelEntropy_rowMargScale_eq_klDivWithTop_iff_paper`,
  `relEntropy_rowMargScale_eq_discreteKLDiv`, `relEntropy_sinkhornPair_eq_discreteKLDiv`,
  `relEntropy_sinkhornLimit_eq_discreteKLDiv`, `extRelEntropy_sinkhornLimit_eq_klDivWithTop`,
  `isLeast_klDivWithTop_approxRowPolytope`,
  `sInf_extRelEntropy_prod_eq_sInf_klDivWithTop_approxRowPolytope`,
  `isMinOn_klDivWithTop_approxRowPolytope_sinkhornLimit`, `tendsto_sinkhornPair_snd_rowSum`,
  `strictConvexOn_discreteKLDiv_right`, `pos_of_isMinOn_klDivWithTop_approxRowPolytope`,
  `unique_isMinOn_klDivWithTop_approxRowPolytope`, `eq_sinkhornLimit_snd_rowSum_of_isMinOn`,
  `existsUnique_isMinOn_klDivWithTop_approxRowPolytope`: forward-KL counterpart to Lemma `2.12`
  (, `matrixscaling_rev.tex:736-751`) and Eq. `(3.2)`
  (, `matrixscaling_rev.tex:848-850`).
- `extRelEntropy_sinkhornLimit_rev_eq_klDivWithTop`,
  `isLeast_klDivWithTop_rev_approxRowPolytope`,
  `sInf_extRelEntropy_prod_rev_eq_sInf_klDivWithTop_approxRowPolytope`,
  `isMinOn_klDivWithTop_rev_approxRowPolytope_sinkhornLimit`,
  `strictConvexOn_discreteKLDiv_left`, `unique_isMinOn_klDivWithTop_rev_approxRowPolytope`,
  `eq_sinkhornLimit_snd_rowSum_of_isMinOn_rev`,
  `existsUnique_isMinOn_klDivWithTop_rev_approxRowPolytope`: Lemma 2.12 (,
  `matrixscaling_rev.tex:736-751`), reducing reversed-KL matrix minimization to `D(p ‖ r)` over
  `approxRowPolytope A c` with unique minimizer `N* 1`.
- `sublinear_marginal_rate_rev`, `l1_sq_marginal_le_rev`: Lemma 2.13 (,
  `matrixscaling_rev.tex:755-774`), establishing the `O(1 / ℓ)` sublinear marginal convergence
  rate in `discreteKLDiv` and `ℓ₁` norm.
-/

public section

namespace Papers.arxiv_2204_07425

open Filter Matrix
open scoped Topology

/-! ### The approximate row-marginal polytope and four-way characterization -/

section ApproxRowPolytope

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The approximate row-marginal polytope `P(A, c)` consisting of all row-marginal vectors `p`
for which `A` is approximately `(p, c)`-scalable. -/
def approxRowPolytope (A : Matrix ι κ ℝ) (c : κ → ℝ) : Set (ι → ℝ) :=
  {p | ApproxScalable A p c}

/-- Definitional equality for `approxRowPolytope`. -/
theorem approxRowPolytope_def (A : Matrix ι κ ℝ) (c : κ → ℝ) :
    approxRowPolytope A c = {p | ApproxScalable A p c} := by rfl

/-- Membership characterization for `approxRowPolytope`. -/
@[simp, grind =] theorem mem_approxRowPolytope_iff {A : Matrix ι κ ℝ} {c : κ → ℝ} {p : ι → ℝ} :
    p ∈ approxRowPolytope A c ↔ ApproxScalable A p c := Iff.rfl

/-- Any matrix `N ∈ colMarginSlice A c` has row-sum vector in `approxRowPolytope A c`. -/
theorem rowSum_mem_approxRowPolytope_of_mem_colMarginSlice {A : Matrix ι κ ℝ} {c : κ → ℝ}
    {N : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hN : N ∈ colMarginSlice A c) :
    (fun i ↦ ∑ j, N i j) ∈ approxRowPolytope A c := by
  obtain ⟨hN_cone, hN_col⟩ := mem_colMarginSlice_iff.mp hN
  exact (approxScalable_iff_exists_hasMarginals hA).mpr
    ⟨N, hN_cone, (hasMarginals_def _ _ _).mpr ⟨fun _ ↦ rfl, hN_col⟩⟩

/-- For `A ≥ 0`, `approxRowPolytope A c` equals the row-sum image of `colMarginSlice A c`. -/
theorem approxRowPolytope_eq_colMarginSlice_image {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (c : κ → ℝ) :
    approxRowPolytope A c = (fun N i ↦ ∑ j, N i j) '' colMarginSlice A c := by
  ext p
  rw [mem_approxRowPolytope_iff, approxScalable_iff_exists_hasMarginals hA, Set.mem_image]
  refine ⟨fun ⟨N, hN_cone, hN_marg⟩ ↦ ?_, fun ⟨N, hN_slice, hp⟩ ↦ ?_⟩
  · rw [hasMarginals_def] at hN_marg
    exact ⟨N, mem_colMarginSlice_iff.mpr ⟨hN_cone, hN_marg.2⟩, funext hN_marg.1⟩
  · obtain ⟨hN_cone, hN_col⟩ := mem_colMarginSlice_iff.mp hN_slice
    exact ⟨N, hN_cone, (hasMarginals_def _ _ _).mpr ⟨fun i ↦ congrFun hp i, hN_col⟩⟩

/-- For `A ≥ 0`, `approxRowPolytope A c` is characterized by total mass preservation and the
support-stable inequality system `∑ i ∈ X, p i + ∑ j ∈ Y, c j ≤ ∑ j, c j`. -/
theorem approxRowPolytope_eq_stable_system {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (c : κ → ℝ) :
    approxRowPolytope A c =
      {p | (∑ i, p i = ∑ j, c j) ∧ ∀ (X : Finset ι) (Y : Finset κ),
        IsSupportStable A X Y → ∑ i ∈ X, p i + ∑ j ∈ Y, c j ≤ ∑ j, c j} := by
  classical
  ext p
  rw [mem_approxRowPolytope_iff, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun ⟨htot, hle⟩ ↦ ?_⟩
  · have hp0 : ∀ i, 0 ≤ p i := hp.nonneg_left hA
    have hc0 : ∀ j, 0 ≤ c j := hp.nonneg_right hA
    obtain ⟨htot, hle⟩ := (approxScalable_iff_rothblumSchneider hA hp0 hc0).mp hp
    exact ⟨htot, fun X Y hXY ↦ hle X Y (isSupportStable_iff.mp hXY)⟩
  · have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by
      have h := hle (Finset.univ.erase i) ∅ (isSupportStable_empty_right A _)
      have hsum : ∑ i' ∈ Finset.univ.erase i, p i' + p i = ∑ j, c j := by
        rw [add_comm, Finset.add_sum_erase Finset.univ p (Finset.mem_univ i), htot]
      simp only [Finset.sum_empty, add_zero] at h
      linarith
    have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by
      have h := hle ∅ (Finset.univ.erase j) (isSupportStable_empty_left A _)
      have hsum : ∑ j' ∈ Finset.univ.erase j, c j' + c j = ∑ j', c j' := by
        rw [add_comm, Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)]
      simp only [Finset.sum_empty, zero_add] at h
      linarith
    exact (approxScalable_iff_rothblumSchneider hA hp0 hc0).mpr
      ⟨htot, fun X Y hXY ↦ hle X Y (isSupportStable_iff.mpr hXY)⟩

/-- For `A ≥ 0` with positive column sums and `c ≥ 0`, `approxRowPolytope A c` coincides with the
base polyhedron of the weighted neighborhood polymatroid rank function `neighborColWeight A c`. -/
theorem approxRowPolytope_eq_basePolyhedron {A : Matrix ι κ ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 ≤ c j) :
    approxRowPolytope A c = basePolyhedron (neighborColWeight A c) := by
  classical
  rw [approxRowPolytope_eq_stable_system hA c]
  ext p
  rw [Set.mem_ofPred_eq, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff,
    neighborColWeight_univ_of_col_pos hA_col]
  refine ⟨fun ⟨htot, hle⟩ ↦ ⟨fun X ↦ ?_, htot⟩, fun ⟨hp, htot⟩ ↦ ⟨htot, fun X Y hXY ↦ ?_⟩⟩
  · have hstab := hle X (nonadjColFinset A X) (isSupportStable_nonadjColFinset A X)
    linarith [neighborColWeight_add_sum_nonadjColFinset A c X]
  · have hsub : Y ⊆ nonadjColFinset A X := isSupportStable_iff_subset_nonadjColFinset.mp hXY
    have hY := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hc j
    linarith [hp X, neighborColWeight_add_sum_nonadjColFinset A c X]

end ApproxRowPolytope

/-! ### Structural and topological properties of `approxRowPolytope A c` -/

section BasicProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every vector in `approxRowPolytope A c` is entrywise nonnegative when `A ≥ 0`. -/
theorem nonneg_of_mem_approxRowPolytope {A : Matrix ι κ ℝ} {c : κ → ℝ} {p : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hp : p ∈ approxRowPolytope A c) (i : ι) : 0 ≤ p i :=
  (mem_approxRowPolytope_iff.mp hp).nonneg_left hA i

/-- Every vector in `approxRowPolytope A c` has total sum equal to `∑ j, c j`. -/
theorem sum_eq_of_mem_approxRowPolytope {A : Matrix ι κ ℝ} {c : κ → ℝ} {p : ι → ℝ}
    (hp : p ∈ approxRowPolytope A c) : ∑ i, p i = ∑ j, c j :=
  (mem_approxRowPolytope_iff.mp hp).sum_eq

/-- For `A ≥ 0`, `approxRowPolytope A c` is convex. -/
theorem convex_approxRowPolytope {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (c : κ → ℝ) :
    Convex ℝ (approxRowPolytope A c) := by
  rw [approxRowPolytope_eq_colMarginSlice_image hA c, convex_iff_add_mem]
  rintro _ ⟨N₁, hN₁, rfl⟩ _ ⟨N₂, hN₂, rfl⟩ a b ha hb hab
  refine ⟨a • N₁ + b • N₂, convex_colMarginSlice A c hN₁ hN₂ ha hb hab, ?_⟩
  ext i
  simp [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For `A ≥ 0`, `approxRowPolytope A c` is compact. -/
theorem isCompact_approxRowPolytope {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (c : κ → ℝ) :
    IsCompact (approxRowPolytope A c) := by
  rw [approxRowPolytope_eq_colMarginSlice_image hA c]
  have hcont : Continuous fun N : Matrix ι κ ℝ ↦ (fun i ↦ ∑ j, N i j) := by fun_prop
  exact (isCompact_colMarginSlice A c).image hcont

/-- For `A ≥ 0` with positive column sums and `c ≥ 0`, `approxRowPolytope A c` is nonempty. -/
theorem approxRowPolytope_nonempty {A : Matrix ι κ ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 ≤ c j) :
    (approxRowPolytope A c).Nonempty :=
  ⟨fun i ↦ ∑ j, colMargScale c A i j,
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (colMargScale_mem_colMarginSlice (mem_supportCone_iff.mpr ⟨hA, fun _ _ h ↦ h⟩) hc hA_col)⟩

/-- Under positive column sums and `c ≥ 0`, `approxRowPolytope A c` is contained in the polymatroid
associated with `neighborColWeight A c`. -/
theorem approxRowPolytope_subset_polymatroid {A : Matrix ι κ ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 ≤ c j) :
    approxRowPolytope A c ⊆ polymatroid (neighborColWeight A c) := by
  classical
  rw [approxRowPolytope_eq_basePolyhedron hA hA_col hc]
  exact basePolyhedron_subset_polymatroid_of_monotone
    (isPolymatroidFn_neighborColWeight A hc).monotone

end BasicProperties

/-! ### Row-normalization KL identities and variational optimization over `approxRowPolytope` -/

section VariationalKL

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sharp KL identity for row normalization `rowMargScale r N`: equality holds in `WithTop ℝ` if
and only if every row sum of `N` is strictly positive. -/
theorem extRelEntropy_rowMargScale_eq_klDivWithTop_iff_paper {A N : Matrix ι κ ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A) :
    extRelEntropy (rowMargScale r N) N = InformationTheory.klDivWithTop r (fun i ↦ ∑ j, N i j) ↔
      ∀ i, 0 < ∑ j, N i j :=
  extRelEntropy_rowMargScale_eq_klDivWithTop_iff hr hN

/-- Finite relative-entropy identity `D(R(N) ‖ N) = D(r ‖ N 1)` when all row sums of
`N ∈ supportCone A` are strictly positive. -/
theorem relEntropy_rowMargScale_eq_discreteKLDiv {A N : Matrix ι κ ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A) (hpos : ∀ i, 0 < ∑ j, N i j) :
    relEntropy (rowMargScale r N) N = InformationTheory.discreteKLDiv r (fun i ↦ ∑ j, N i j) := by
  have hext := (extRelEntropy_rowMargScale_eq_klDivWithTop_iff hr hN).mpr hpos
  have hsupp : ∀ i j, N i j = 0 → rowMargScale r N i j = 0 := fun i j hz ↦ by
    rw [rowMargScale_apply, hz, mul_zero, ite_self]
  rw [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hpos i).ne'),
    WithTop.coe_inj] at hext
  exact hext

/-- Along the Sinkhorn pair sequence, `D(M_k ‖ N_k) = D(r ‖ N_k 1)` for all `k`. -/
theorem relEntropy_sinkhornPair_eq_discreteKLDiv {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) :
    relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 =
      InformationTheory.discreteKLDiv r (fun i ↦ ∑ j, (sinkhornPair A r c k).2 i j) := by
  rw [sinkhornPair_fst]
  exact relEntropy_rowMargScale_eq_discreteKLDiv hr
    (mem_colMarginSlice_iff.mp (sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc k)).1
    (sum_sinkhornPair_snd_row_pos hA hA_row hA_col hr hc k)

/-- At the Sinkhorn limit `(M*, N*)`, `D(M* ‖ N*) = D(r ‖ N* 1)`. -/
theorem relEntropy_sinkhornLimit_eq_discreteKLDiv {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    relEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2 =
      InformationTheory.discreteKLDiv r (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) := by
  rw [sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc]
  exact relEntropy_rowMargScale_eq_discreteKLDiv hr
    (mem_colMarginSlice_iff.mp (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
    (sum_sinkhornLimit_snd_row_pos hA hA_row hA_col hr hc)

/-- At the Sinkhorn limit `(M*, N*)`, the extended relative entropy equals `klDivWithTop r (N* 1)`.
-/
theorem extRelEntropy_sinkhornLimit_eq_klDivWithTop {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    extRelEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2 =
      InformationTheory.klDivWithTop r (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) := by
  rw [sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc]
  exact (extRelEntropy_rowMargScale_eq_klDivWithTop_iff hr
    (mem_colMarginSlice_iff.mp (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1).mpr
    (sum_sinkhornLimit_snd_row_pos hA hA_row hA_col hr hc)

/-- `D(M* ‖ N*)` is the least value of `klDivWithTop r` on `approxRowPolytope A c`. -/
theorem isLeast_klDivWithTop_approxRowPolytope {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    IsLeast ((fun p ↦ InformationTheory.klDivWithTop r p) '' approxRowPolytope A c)
      (extRelEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2) := by
  refine ⟨⟨fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j,
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc),
    (extRelEntropy_sinkhornLimit_eq_klDivWithTop hA hA_row hA_col hr hc).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [approxRowPolytope_eq_colMarginSlice_image hA c] at hp
  obtain ⟨N, hN, rfl⟩ := hp
  obtain ⟨⟨M, hM, hMN⟩, _⟩ := alternating_row_inf hA hA_row hr (mem_colMarginSlice_iff.mp hN).1
  dsimp only
  rw [← hMN]
  exact isMinOn_iff.mp (isMinOn_extRelEntropy_sinkhornLimit hA hA_row hA_col hr hc) (M, N) ⟨hM, hN⟩

/-- Equality of variational infima `inf_{M ∈ R, N ∈ C} D(M ‖ N) = inf_{p ∈ P(A, c)} D(r ‖ p)`. -/
theorem sInf_extRelEntropy_prod_eq_sInf_klDivWithTop_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    sInf ((fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2) ''
        (rowMarginSlice A r ×ˢ colMarginSlice A c)) =
      sInf ((fun p ↦ InformationTheory.klDivWithTop r p) '' approxRowPolytope A c) := by
  have hleast_prod : IsLeast ((fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2) ''
      (rowMarginSlice A r ×ˢ colMarginSlice A c))
      (extRelEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2) := by
    refine ⟨⟨sinkhornLimit A r c, sinkhornLimit_mem_prod hA hA_row hA_col hr hc, rfl⟩, ?_⟩
    rintro _ ⟨PQ, hPQ, rfl⟩
    exact isMinOn_iff.mp (isMinOn_extRelEntropy_sinkhornLimit hA hA_row hA_col hr hc) PQ hPQ
  rw [hleast_prod.csInf_eq,
    (isLeast_klDivWithTop_approxRowPolytope hA hA_row hA_col hr hc).csInf_eq]

/-- The row-sum vector `N* 1` of the Sinkhorn limit minimizes `klDivWithTop r` on
`approxRowPolytope A c`. -/
theorem isMinOn_klDivWithTop_approxRowPolytope_sinkhornLimit
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    IsMinOn (fun p ↦ InformationTheory.klDivWithTop r p) (approxRowPolytope A c)
      (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) := by
  rw [isMinOn_iff]
  intro p hp
  rw [← extRelEntropy_sinkhornLimit_eq_klDivWithTop hA hA_row hA_col hr hc]
  exact (isLeast_klDivWithTop_approxRowPolytope hA hA_row hA_col hr hc).2 ⟨p, hp, rfl⟩

/-- The Sinkhorn iterate row sums `N_k 1` converge to `N* 1`. -/
theorem tendsto_sinkhornPair_snd_rowSum {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    Tendsto (fun k i ↦ ∑ j, (sinkhornPair A r c k).2 i j) atTop
      (𝓝 (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j)) := by
  have hcont : Continuous fun N : Matrix ι κ ℝ ↦ (fun i ↦ ∑ j, N i j) := by fun_prop
  exact hcont.continuousAt.tendsto.comp (tendsto_sinkhornPair_snd hA hA_row hA_col hr hc)

/-- Strict convexity of `p ↦ InformationTheory.discreteKLDiv r p` on `{p | ∀ i, 0 < p i}` whenever
`r > 0`. -/
theorem strictConvexOn_discreteKLDiv_right {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    StrictConvexOn ℝ {p : ι → ℝ | ∀ i, 0 < p i}
      (fun p ↦ InformationTheory.discreteKLDiv r p) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab i ↦ ?_, fun p₁ hp₁ p₂ hp₂ hp12 a b ha hb hab ↦ ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      simp [hab, hp₂ i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp₁ i)) (mul_nonneg hb (hp₂ i).le)
  · have hpos_mid : ∀ i, 0 < (a • p₁ + b • p₂) i := fun i ↦
      add_pos (mul_pos ha (hp₁ i)) (mul_pos hb (hp₂ i))
    dsimp only
    rw [InformationTheory.discreteKLDiv_eq_sum_sub (fun i h ↦ absurd h (hpos_mid i).ne'),
      InformationTheory.discreteKLDiv_eq_sum_sub (fun i h ↦ absurd h (hp₁ i).ne'),
      InformationTheory.discreteKLDiv_eq_sum_sub (fun i h ↦ absurd h (hp₂ i).ne'),
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp12
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hconc := _root_.strictConcaveOn_log_Ioi.concaveOn.2 (hp₁ i) (hp₂ i) ha.le hb.le hab
      simp only [smul_eq_mul] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc (hr i).le
      have hrlog : r i * Real.log (r i) =
          a * (r i * Real.log (r i)) + b * (r i * Real.log (r i)) := by
        rw [← add_mul, hab, one_mul]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
      linarith
    · have hsconc := _root_.strictConcaveOn_log_Ioi.2 (hp₁ i₀) (hp₂ i₀) hi₀ ha hb hab
      simp only [smul_eq_mul] at hsconc
      have hmul := mul_lt_mul_of_pos_left hsconc (hr i₀)
      have hrlog : r i₀ * Real.log (r i₀) =
          a * (r i₀ * Real.log (r i₀)) + b * (r i₀ * Real.log (r i₀)) := by
        rw [← add_mul, hab, one_mul]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
      linarith

/-- Any minimizer of `klDivWithTop r` over `approxRowPolytope A c` is coordinatewise strictly
positive. -/
theorem pos_of_isMinOn_klDivWithTop_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p : ι → ℝ} (hp : p ∈ approxRowPolytope A c)
    (hmin : IsMinOn (fun q ↦ InformationTheory.klDivWithTop r q) (approxRowPolytope A c) p) :
    ∀ i, 0 < p i := by
  have hp_lim : (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) ∈ approxRowPolytope A c :=
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)
  have hle := isMinOn_iff.mp hmin (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) hp_lim
  have hlim_ne :
      InformationTheory.klDivWithTop r (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) ≠ ⊤ := by
    rw [← extRelEntropy_sinkhornLimit_eq_klDivWithTop hA hA_row hA_col hr hc,
      extRelEntropy_sinkhornLimit_eq_relEntropy hA hA_row hA_col hr hc]
    exact WithTop.coe_ne_top
  have hp_ne : InformationTheory.klDivWithTop r p ≠ ⊤ := ne_top_of_le_ne_top hlim_ne hle
  have hsupp := (InformationTheory.klDivWithTop_ne_top_iff r p).mp hp_ne
  intro i
  exact (nonneg_of_mem_approxRowPolytope hA hp i).lt_of_ne' fun h0 ↦ (hr i).ne' (hsupp i h0)

/-- Any two minimizers of `klDivWithTop r` over `approxRowPolytope A c` coincide. -/
theorem unique_isMinOn_klDivWithTop_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p₁ p₂ : ι → ℝ}
    (hp₁ : p₁ ∈ approxRowPolytope A c)
    (hmin₁ : IsMinOn (fun p ↦ InformationTheory.klDivWithTop r p) (approxRowPolytope A c) p₁)
    (hp₂ : p₂ ∈ approxRowPolytope A c)
    (hmin₂ : IsMinOn (fun p ↦ InformationTheory.klDivWithTop r p) (approxRowPolytope A c) p₂) :
    p₁ = p₂ := by
  by_contra hne
  let p_mid : ι → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hp_mid : p_mid ∈ approxRowPolytope A c :=
    convex_approxRowPolytope hA c hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hpos₁ := pos_of_isMinOn_klDivWithTop_approxRowPolytope hA hA_row hA_col hr hc hp₁ hmin₁
  have hpos₂ := pos_of_isMinOn_klDivWithTop_approxRowPolytope hA hA_row hA_col hr hc hp₂ hmin₂
  have hlt := (strictConvexOn_discreteKLDiv_right hr).2 hpos₁ hpos₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpos_mid : ∀ i, 0 < p_mid i := fun i ↦ by dsimp [p_mid]; linarith [hpos₁ i, hpos₂ i]
  have hle₁ := isMinOn_iff.mp hmin₁ p_mid hp_mid
  have hle₂ := isMinOn_iff.mp hmin₂ p_mid hp_mid
  rw [InformationTheory.klDivWithTop_eq_coe (fun i h ↦ absurd h (hpos₁ i).ne'),
    InformationTheory.klDivWithTop_eq_coe (fun i h ↦ absurd h (hpos_mid i).ne'),
    WithTop.coe_le_coe] at hle₁
  rw [InformationTheory.klDivWithTop_eq_coe (fun i h ↦ absurd h (hpos₂ i).ne'),
    InformationTheory.klDivWithTop_eq_coe (fun i h ↦ absurd h (hpos_mid i).ne'),
    WithTop.coe_le_coe] at hle₂
  dsimp only [smul_eq_mul] at hlt
  change InformationTheory.discreteKLDiv r p_mid < _ at hlt
  linarith

/-- Any minimizer `p_star ∈ approxRowPolytope A c` of `klDivWithTop r` equals `N* 1`. -/
theorem eq_sinkhornLimit_snd_rowSum_of_isMinOn
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p_star : ι → ℝ}
    (hp : p_star ∈ approxRowPolytope A c)
    (hmin : IsMinOn (fun p ↦ InformationTheory.klDivWithTop r p) (approxRowPolytope A c) p_star) :
    p_star = fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j :=
  unique_isMinOn_klDivWithTop_approxRowPolytope hA hA_row hA_col hr hc hp hmin
    (rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc))
    (isMinOn_klDivWithTop_approxRowPolytope_sinkhornLimit hA hA_row hA_col hr hc)

/-- Existence and uniqueness of the minimizer of `klDivWithTop r` over `approxRowPolytope A c`. -/
theorem existsUnique_isMinOn_klDivWithTop_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    ∃! p_star : ι → ℝ, p_star ∈ approxRowPolytope A c ∧
      IsMinOn (fun p ↦ InformationTheory.klDivWithTop r p) (approxRowPolytope A c) p_star :=
  ⟨fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j,
    ⟨rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
        (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc),
      isMinOn_klDivWithTop_approxRowPolytope_sinkhornLimit hA hA_row hA_col hr hc⟩,
    fun _ ⟨hp, hmin⟩ ↦ eq_sinkhornLimit_snd_rowSum_of_isMinOn hA hA_row hA_col hr hc hp hmin⟩

end VariationalKL

/-! ### Reversed-KL variational reduction and sublinear marginal convergence -/

section ReversedVariationalKL

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- At the Sinkhorn limit `(M*, N*)`, the reversed extended relative entropy equals
`klDivWithTop (N* 1) r`. -/
theorem extRelEntropy_sinkhornLimit_rev_eq_klDivWithTop {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    extRelEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1 =
      InformationTheory.klDivWithTop (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) r := by
  rw [sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc]
  exact extRelEntropy_rowMargScale_rev_eq_klDivWithTop hr
    (mem_colMarginSlice_iff.mp (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1

/-- `D(N* ‖ M*)` is the least value of `p ↦ klDivWithTop p r` on `approxRowPolytope A c`. -/
theorem isLeast_klDivWithTop_rev_approxRowPolytope {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    IsLeast ((fun p ↦ InformationTheory.klDivWithTop p r) '' approxRowPolytope A c)
      (extRelEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1) := by
  refine ⟨⟨fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j,
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc),
    (extRelEntropy_sinkhornLimit_rev_eq_klDivWithTop hA hA_row hA_col hr hc).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [approxRowPolytope_eq_colMarginSlice_image hA c] at hp
  obtain ⟨N, hN, rfl⟩ := hp
  obtain ⟨⟨M, hM, hMN⟩, _⟩ := alternating_row_inf_rev hA hA_row hr (mem_colMarginSlice_iff.mp hN).1
  dsimp only
  rw [← extRelEntropy_rowMargScale_rev_eq_klDivWithTop hr (mem_colMarginSlice_iff.mp hN).1,
    ← hMN]
  exact isMinOn_iff.mp (isMinOn_extRelEntropy_rev_sinkhornLimit hA hA_row hA_col hr hc)
    (M, N) ⟨hM, hN⟩

/-- Equality of reversed-KL variational infima
`inf_{M ∈ R, N ∈ C} D(N ‖ M) = inf_{p ∈ P(A, c)} D(p ‖ r)`. -/
theorem sInf_extRelEntropy_prod_rev_eq_sInf_klDivWithTop_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    sInf ((fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1) ''
        (rowMarginSlice A r ×ˢ colMarginSlice A c)) =
      sInf ((fun p ↦ InformationTheory.klDivWithTop p r) '' approxRowPolytope A c) := by
  have hleast_prod : IsLeast ((fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1) ''
      (rowMarginSlice A r ×ˢ colMarginSlice A c))
      (extRelEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1) := by
    refine ⟨⟨sinkhornLimit A r c, sinkhornLimit_mem_prod hA hA_row hA_col hr hc, rfl⟩, ?_⟩
    rintro _ ⟨PQ, hPQ, rfl⟩
    exact isMinOn_iff.mp (isMinOn_extRelEntropy_rev_sinkhornLimit hA hA_row hA_col hr hc) PQ hPQ
  rw [hleast_prod.csInf_eq,
    (isLeast_klDivWithTop_rev_approxRowPolytope hA hA_row hA_col hr hc).csInf_eq]

/-- The row-sum vector `N* 1` of the Sinkhorn limit minimizes `p ↦ klDivWithTop p r` on
`approxRowPolytope A c`. -/
theorem isMinOn_klDivWithTop_rev_approxRowPolytope_sinkhornLimit
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c)
      (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) := by
  rw [isMinOn_iff]
  intro p hp
  rw [← extRelEntropy_sinkhornLimit_rev_eq_klDivWithTop hA hA_row hA_col hr hc]
  exact (isLeast_klDivWithTop_rev_approxRowPolytope hA hA_row hA_col hr hc).2 ⟨p, hp, rfl⟩

/-- Strict convexity of `p ↦ InformationTheory.discreteKLDiv p r` on `{p | ∀ i, 0 ≤ p i}` whenever
`r > 0`. -/
theorem strictConvexOn_discreteKLDiv_left {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    StrictConvexOn ℝ {p : ι → ℝ | ∀ i, 0 ≤ p i}
      (fun p ↦ InformationTheory.discreteKLDiv p r) := by
  have hset : {p : ι → ℝ | ∀ i, 0 ≤ p i} =
      {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∀ i, r i = 0 → p i = 0} := by
    ext p
    exact ⟨fun hp ↦ ⟨hp, fun i hri ↦ absurd hri (hr i).ne'⟩, fun hp ↦ hp.1⟩
  rw [hset]
  exact InformationTheory.strictConvexOn_discreteKLDiv_left r

/-- Any two minimizers of `p ↦ klDivWithTop p r` over `approxRowPolytope A c` coincide. -/
theorem unique_isMinOn_klDivWithTop_rev_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) {p₁ p₂ : ι → ℝ}
    (hp₁ : p₁ ∈ approxRowPolytope A c)
    (hmin₁ : IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c) p₁)
    (hp₂ : p₂ ∈ approxRowPolytope A c)
    (hmin₂ : IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c) p₂) :
    p₁ = p₂ := by
  by_contra hne
  let p_mid : ι → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hp_mid : p_mid ∈ approxRowPolytope A c :=
    convex_approxRowPolytope hA c hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_discreteKLDiv_left hr).2
    (nonneg_of_mem_approxRowPolytope hA hp₁) (nonneg_of_mem_approxRowPolytope hA hp₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcoe : ∀ q : ι → ℝ,
      InformationTheory.klDivWithTop q r = ↑(InformationTheory.discreteKLDiv q r) :=
    fun q ↦ InformationTheory.klDivWithTop_eq_coe fun i hi ↦ absurd hi (hr i).ne'
  have hle₁ := isMinOn_iff.mp hmin₁ p_mid hp_mid
  have hle₂ := isMinOn_iff.mp hmin₂ p_mid hp_mid
  rw [hcoe p₁, hcoe p_mid, WithTop.coe_le_coe] at hle₁
  rw [hcoe p₂, hcoe p_mid, WithTop.coe_le_coe] at hle₂
  dsimp only [smul_eq_mul] at hlt
  change InformationTheory.discreteKLDiv p_mid r < _ at hlt
  linarith

/-- Any minimizer `p_star ∈ approxRowPolytope A c` of `p ↦ klDivWithTop p r` equals `N* 1`. -/
theorem eq_sinkhornLimit_snd_rowSum_of_isMinOn_rev
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p_star : ι → ℝ}
    (hp : p_star ∈ approxRowPolytope A c)
    (hmin : IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c) p_star) :
    p_star = fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j :=
  unique_isMinOn_klDivWithTop_rev_approxRowPolytope hA hr hp hmin
    (rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc))
    (isMinOn_klDivWithTop_rev_approxRowPolytope_sinkhornLimit hA hA_row hA_col hr hc)

/-- Existence and uniqueness of the minimizer of `p ↦ klDivWithTop p r` over
`approxRowPolytope A c`. -/
theorem existsUnique_isMinOn_klDivWithTop_rev_approxRowPolytope
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    ∃! p_star : ι → ℝ, p_star ∈ approxRowPolytope A c ∧
      IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c) p_star :=
  ⟨fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j,
    ⟨rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
        (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc),
      isMinOn_klDivWithTop_rev_approxRowPolytope_sinkhornLimit hA hA_row hA_col hr hc⟩,
    fun _ ⟨hp, hmin⟩ ↦
      eq_sinkhornLimit_snd_rowSum_of_isMinOn_rev hA hA_row hA_col hr hc hp hmin⟩

/-- Sublinear `O(1 / ℓ)` convergence of Sinkhorn row marginals `p^(ℓ) = N_ℓ 1` to `p* = N* 1` in
`ℓ₁` norm and reversed KL divergence. -/
theorem sublinear_marginal_rate_rev {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑ i, |(∑ j, (sinkhornPair A r c ℓ).2 i j) - ∑ j, (sinkhornLimit A r c).2 i j|) ^ 2 /
          (2 * ∑ j, c j) ≤
        InformationTheory.discreteKLDiv (fun i ↦ ∑ j, (sinkhornPair A r c ℓ).2 i j)
          (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) ∧
      InformationTheory.discreteKLDiv (fun i ↦ ∑ j, (sinkhornPair A r c ℓ).2 i j)
          (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) ≤
        relEntropy (sinkhornLimit A r c).2
          (((∑ j, c j) / (∑ i, r i)) • (sinkhornPair A r c 0).1) / (ℓ : ℝ) := by
  by_cases hne : IsEmpty ι
  · rw [InformationTheory.discreteKLDiv_eq_sum, relEntropy_def]
    simp_rw [Finset.univ_eq_empty (α := ι), Finset.sum_empty]
    rw [zero_pow (Nat.succ_ne_zero 1), zero_div, zero_div]
    exact ⟨le_rfl, le_rfl⟩
  have : Nonempty ι := not_isEmpty_iff.mp hne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty κ := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    exact (hA_row i₀).ne' (Finset.sum_eq_zero fun j _ ↦ (IsEmpty.false j).elim)
  have hC_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  let p_l : ι → ℝ := fun i ↦ ∑ j, (sinkhornPair A r c ℓ).2 i j
  let p_star : ι → ℝ := fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j
  have hp_mem : p_l ∈ approxRowPolytope A c :=
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc ℓ)
  have hps_mem : p_star ∈ approxRowPolytope A c :=
    rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
      (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)
  have hp_sum : ∑ i, p_l i = ∑ j, c j := sum_eq_of_mem_approxRowPolytope hp_mem
  have hps_sum : ∑ i, p_star i = ∑ j, c j := sum_eq_of_mem_approxRowPolytope hps_mem
  have hpinsker := pinsker_ineq (nonneg_of_mem_approxRowPolytope hA hp_mem)
    (nonneg_of_mem_approxRowPolytope hA hps_mem) (hp_sum.trans hps_sum.symm)
    (hp_sum ▸ hC_pos) fun i h0 ↦
      absurd h0 (sum_sinkhornLimit_snd_row_pos hA hA_row hA_col hr hc i).ne'
  rw [hp_sum] at hpinsker
  have hpyth := discreteKLDiv_pythagorean (convex_approxRowPolytope hA c)
    (fun _ hp ↦ ⟨nonneg_of_mem_approxRowPolytope hA hp, sum_eq_of_mem_approxRowPolytope hp⟩)
    hr hps_mem (isMinOn_klDivWithTop_rev_approxRowPolytope_sinkhornLimit hA hA_row hA_col hr hc)
    hp_mem
  have hsub := sublinear_rate_rev_sinkhornLimit hA hA_row hA_col hr hc hℓ
  rw [relEntropy_sinkhornPair_rev_eq_discreteKLDiv hA hA_row hA_col hr hc ℓ,
    relEntropy_sinkhornLimit_rev_eq_discreteKLDiv hA hA_row hA_col hr hc] at hsub
  refine ⟨hpinsker, ?_⟩
  change InformationTheory.discreteKLDiv p_l p_star ≤ _
  linarith only [hpyth, hsub]

/-- Quadratic `ℓ₁` convergence rate `‖p^(ℓ) - p*‖₁² ≤ 2 C D(N* ‖ (C/R) M_0) / ℓ` for row
marginals of Sinkhorn iterates. -/
theorem l1_sq_marginal_le_rev {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑ i, |(∑ j, (sinkhornPair A r c ℓ).2 i j) - ∑ j, (sinkhornLimit A r c).2 i j|) ^ 2 ≤
      2 * (∑ j, c j) *
        relEntropy (sinkhornLimit A r c).2
          (((∑ j, c j) / (∑ i, r i)) • (sinkhornPair A r c 0).1) / (ℓ : ℝ) := by
  by_cases hne : IsEmpty ι
  · rw [relEntropy_def]
    simp_rw [Finset.univ_eq_empty (α := ι), Finset.sum_empty]
    rw [zero_pow (Nat.succ_ne_zero 1), mul_zero, zero_div]
  have : Nonempty ι := not_isEmpty_iff.mp hne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty κ := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    exact (hA_row i₀).ne' (Finset.sum_eq_zero fun j _ ↦ (IsEmpty.false j).elim)
  have hC_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  obtain ⟨h1, h2⟩ := sublinear_marginal_rate_rev hA hA_row hA_col hr hc hℓ
  exact ((div_le_iff₀ (mul_pos zero_lt_two hC_pos)).mp (h1.trans h2)).trans_eq (by ring)

end ReversedVariationalKL

end Papers.arxiv_2204_07425
