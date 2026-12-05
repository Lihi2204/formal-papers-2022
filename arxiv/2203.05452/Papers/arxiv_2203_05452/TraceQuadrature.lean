module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Trace-Augmented Positive Cell-Average Quadrature and Modal CFL Weights

Complete, `sorry`-free formalization of the cell-average trace quadrature existence theory,
modal orthonormal basis transfer weights, and CFL surface-to-trace weight ratio identity from
Section 3.1 and Remark 3.2 of `main.tex`, placed in the canonical
`NumericalAnalysis` namespace.

## Mathematical overview

1. **Discrete point-separating trace representation and positivity-preserving splitting**:
   Given a subspace `P : Submodule ℝ (X → ℝ)` separated by volume quadrature nodes
   `y : Fin Nv → X`, any surface trace functional `f ↦ ∑ k, s k * f (x k)` admits transfer weights
   `α : Fin Nv → ℝ` satisfying `∑ k, s k * f (x k) = ∑ i, α i * f (y i)` on `P`, as well as a
   unique discrete `ϖ`-weighted Riesz representer `g ∈ P` when `ϖ > 0`. Choosing the maximal
   positivity-preserving step `modalTraceEpsilon ϖ α = min_{α_i > 0} (ϖ_i / α_i)` splits any
   normalized positive volume quadrature into nonnegative volume weights `ν_i = ϖ_i - ε α_i ≥ 0`
   and strictly positive trace weights `β_k = ε s_k > 0` summing to `1`.
2. **Repaired measure-theoretic trace quadrature on compact Euclidean cells**:
   Under an open-positive subtype measure `(Measure.comap Subtype.val μ).IsOpenPosMeasure` on a
   compact set `κ ⊆ EuclideanSpace ℝ (Fin d)` with `0 < μ κ < ⊤` (in particular Lebesgue `volume`
   whenever `closure (interior κ) = κ` and `(interior κ).Nonempty`), any positive-weight volume
   quadrature exact on products `f * g` (`f, g ∈ P`) separates points of `P`, forces
   `FiniteDimensional ℝ P`, and yields nonnegative volume weights `ν` and strictly positive trace
   weights `β` integrating cell averages `⨍ z : κ, f z ∂(Measure.comap Subtype.val μ)` exactly.
3. **Counterexample to the unguarded compact-set statement**:
   On `κ ⊂ EuclideanSpace ℝ (Fin 1)` isometric to `[0, 1] ∪ {2}` (compact with isolated point `2`
   of Lebesgue measure `0`), the `1`-point midpoint quadrature `(y₀ = 1/2, ϖ₀ = 1)` integrates all
   products in `P = span {1, 1_{z = 2}}` exactly, yet no `ν₀ ≥ 0` and `β₀ > 0` at `x₀ = 2` can
   reproduce the cell average on `P`.
4. **Modal orthonormal basis formula and CFL weight ratio**:
   For a basis `b : Module.Basis (Fin Np) ℝ P` orthonormal with respect to the discrete `ϖ`-inner
   product (or `L²` integral), `modalTraceAlpha` gives closed-form transfer weights `α_i`, and
   when `1 ∈ P` and `s > 0` (`Nf ≥ 1`), `{i | 0 < α_i}` is nonempty and `s_k / β_k = ε⁻¹` equals
   the nodal supremum of the modal trace kernel.
5. **Concrete degree-`1` Gauss–Legendre witness on `[-1, 1]`**:
   Explicit `2`-point Gauss–Legendre nodes `±1 / √3`, orthonormal affine Legendre modes
   `φ₀(z) = 1`, `φ₁(z) = √3 z`, and endpoint traces `-1, 1` with both symmetric (`s = (1/2, 1/2)`)
   and asymmetric (`s = (1/4, 3/4)`) positive surface weights.

## Main declarations

* Splitting step: `NumericalAnalysis.modalTraceEpsilon`,
  `NumericalAnalysis.modalTraceEpsilon_def`, `NumericalAnalysis.modalTraceEpsilon_pos`,
  `NumericalAnalysis.sub_modalTraceEpsilon_mul_nonneg`,
  `NumericalAnalysis.inv_modalTraceEpsilon_eq_sup'_filter`,
  `NumericalAnalysis.inv_modalTraceEpsilon_eq_sup'_univ`.
* Discrete point-separating core:
  `NumericalAnalysis.finiteDimensional_of_separating_nodes`,
  `NumericalAnalysis.exists_trace_transfer_of_separating`,
  `NumericalAnalysis.existsUnique_riesz_representer_of_separating`,
  `NumericalAnalysis.exists_convex_trace_quadrature_of_separating`.
* Repaired measure-theoretic existence:
  `NumericalAnalysis.isOpenPosMeasure_comap_subtype_of_subset_closure_interior`,
  `NumericalAnalysis.isOpenPosMeasure_comap_volume_and_ne_zero_ne_top`,
  `NumericalAnalysis.separatesPoints_of_exact_mul_quadrature`,
  `NumericalAnalysis.exists_average_trace_quadrature_of_isOpenPosMeasure`,
  `NumericalAnalysis.exists_cellAverage_trace_quadrature`,
  `NumericalAnalysis.exists_cellAverage_trace_quadrature_volume`.
* Sharpness counterexample:
  `NumericalAnalysis.not_exists_trace_quadrature_compact_isolated_point`.
* Modal formula and CFL ratio:
  `NumericalAnalysis.modalTraceAlpha`, `NumericalAnalysis.modalTraceAlpha_def`,
  `NumericalAnalysis.modalTraceAlpha_apply`,
  `NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_orthonormal`,
  `NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_integral_orthonormal`,
  `NumericalAnalysis.modal_trace_s_div_beta_eq_sup'`,
  `NumericalAnalysis.modal_trace_s_div_beta_eq_vol_mul_sup'`.
* Concrete degree-`1` Gauss–Legendre witness on `[-1, 1]`:
  `NumericalAnalysis.gaussLegendreTwoNode`, `NumericalAnalysis.affineLegendreMode`,
  `NumericalAnalysis.exact_mul_gaussLegendreTwo_affine`,
  `NumericalAnalysis.orthonormal_affineLegendreMode`,
  `NumericalAnalysis.gaussLegendreTwo_symmetric_trace_witness`,
  `NumericalAnalysis.gaussLegendreTwo_asymmetric_trace_witness`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{sec:cell-av-scheme}`):
  - Cell-average quadrature splitting and unit-sum condition (`\label{eqn:surfquad}`,
    `\label{eqn:surfquadsum}`): `NumericalAnalysis.exists_cellAverage_trace_quadrature`,
    `NumericalAnalysis.exists_cellAverage_trace_quadrature_volume`.
  - Lemma 3.1 (`\label{lem:existquad}`, `\label{eqn:exactint}`, `\label{eqn:exactint_on_Pk}`,
    `\label{eqn:defalpha2}`, `\label{eqn:defalpha}`):
    `NumericalAnalysis.exists_trace_transfer_of_separating`,
    `NumericalAnalysis.existsUnique_riesz_representer_of_separating`,
    `NumericalAnalysis.exists_average_trace_quadrature_of_isOpenPosMeasure`,
    `NumericalAnalysis.exists_cellAverage_trace_quadrature`,
    `NumericalAnalysis.exists_cellAverage_trace_quadrature_volume`.
  - Corollary 3.2 (`\label{th:quad_modal}`, `\label{eqn:alphamodal}`, `\label{eqn:surfrepbasis}`):
    `NumericalAnalysis.modalTraceAlpha`,
    `NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_orthonormal`,
    `NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_integral_orthonormal`.
* `main.tex`, Section 3.3, Remark 3.2 (`\label{eq:def_s_over_beta}`):
  - `NumericalAnalysis.modalTraceEpsilon`,
    `NumericalAnalysis.exists_pos_modalTraceAlpha`,
    `NumericalAnalysis.modal_trace_s_div_beta_eq_sup'`,
    `NumericalAnalysis.modal_trace_s_div_beta_eq_vol_mul_sup'`.

## Formalization notes

* **Note A (Lemma 3.1 lines 419–436)**:
  Lemma 3.1 assumes only that `κ ⊂ ℝ^d` is compact, claiming in its proof (line 433) that
  `(f, g) ↦ ∫_κ f(y) g(y) dV` defines a positive-definite scalar product on `C⁰(κ, ℝ)`. When `κ`
  has isolated points or lower-dimensional components of Lebesgue measure zero (such as
  `κ = [0, 1] ∪ {2}` in `ℝ¹`), continuous functions supported on the null component have zero
  `L²(κ)` norm while taking nonzero trace values at `x_k ∈ κ`, refuting Lemma 3.1 as literally
  stated (`NumericalAnalysis.not_exists_trace_quadrature_compact_isolated_point`). Requiring the
  induced subtype measure `Measure.comap Subtype.val μ` on `κ` to satisfy `IsOpenPosMeasure` with
  `0 < μ κ < ⊤` (in particular Lebesgue `volume` when `closure (interior κ) = κ` and
  `(interior κ).Nonempty`, as holds for all regular polygonal/polyhedral mesh elements) restores
  positive-definiteness and the full conclusion
  (`NumericalAnalysis.exists_cellAverage_trace_quadrature`,
  `NumericalAnalysis.exists_cellAverage_trace_quadrature_volume`).
* **Cell-volume normalization clarification (Lemma 3.1 line 438, Corollary 3.2 line 460,
  Remark 3.2 line 666, and Section 4.1 line 823)**:
  Equation `\label{eqn:exactint}` integrates against unnormalized volume `dV` (`∑_i ϖ_i = |κ|`),
  whereas line 438 writes `⟨f⟩_κ = ∑_i ϖ_i f(y_i)` and Remark 3.2 writes `s_k / β_k = max_i ∑_j ∑_l
  s_l φ_j(x_l) φ_j(y_i)` using cell-average normalized weights `ϖ_i / |κ|` (`∑_i ϖ_i / |κ| = 1`)
  and cell-average orthonormal modes `⟨φ_i, φ_j⟩_κ = δ_{ij}` (`M_k^κ = |κ|` in Section 4.1 line
  823). Both the normalized unit-sum form (`NumericalAnalysis.modal_trace_s_div_beta_eq_sup'`) and
  the unnormalized `|κ|`-scaled form (`NumericalAnalysis.modal_trace_s_div_beta_eq_vol_mul_sup'`)
  are proved explicitly.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2203_05452

namespace NumericalAnalysis

/-! ### Maximal positivity-preserving quadrature splitting step -/

section SplittingStep

/-- Maximal positivity-preserving splitting step `ε = min_{i : α i > 0} (ϖ i / α i)` for volume
weights `ϖ : Fin Nv → ℝ` and trace-transfer weights `α : Fin Nv → ℝ`, defaulting to `1` when
`α i ≤ 0` for every `i : Fin Nv`. -/
noncomputable def modalTraceEpsilon {Nv : ℕ} (ϖ α : Fin Nv → ℝ) : ℝ :=
  if h : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty then
    (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).inf' h (fun i ↦ ϖ i / α i)
  else
    1

/-- Definitional unfolding of `modalTraceEpsilon`. -/
theorem modalTraceEpsilon_def {Nv : ℕ} (ϖ α : Fin Nv → ℝ) :
    modalTraceEpsilon ϖ α =
      if h : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty then
        (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).inf' h (fun i ↦ ϖ i / α i)
      else
        1 := rfl

/-- When `{i | 0 < α i}` is nonempty, `modalTraceEpsilon ϖ α` equals the finite infimum of
`ϖ i / α i` over `{i | 0 < α i}`. -/
theorem modalTraceEpsilon_eq_inf' {Nv : ℕ} (ϖ α : Fin Nv → ℝ)
    (h : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty) :
    modalTraceEpsilon ϖ α =
      (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).inf' h (fun i ↦ ϖ i / α i) := by
  simp [modalTraceEpsilon_def, h]

/-- When `α i ≤ 0` for every `i`, `modalTraceEpsilon ϖ α` takes the default positive value `1`. -/
theorem modalTraceEpsilon_eq_one_of_forall_nonpos {Nv : ℕ} (ϖ : Fin Nv → ℝ) {α : Fin Nv → ℝ}
    (hα : ∀ i : Fin Nv, α i ≤ 0) :
    modalTraceEpsilon ϖ α = 1 := by
  have hne : ¬ (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty := by
    rintro ⟨i, hi⟩
    exact not_lt_of_ge (hα i) (Finset.mem_filter.mp hi).2
  simp [modalTraceEpsilon_def, hne]

@[simp, grind =]
theorem modalTraceEpsilon_zero_right {Nv : ℕ} (ϖ : Fin Nv → ℝ) :
    modalTraceEpsilon ϖ 0 = 1 :=
  modalTraceEpsilon_eq_one_of_forall_nonpos ϖ (fun _ ↦ le_rfl)

/-- For strictly positive volume weights `ϖ`, `modalTraceEpsilon ϖ α` is strictly positive for any
`α : Fin Nv → ℝ`. -/
theorem modalTraceEpsilon_pos {Nv : ℕ} {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i)
    (α : Fin Nv → ℝ) :
    0 < modalTraceEpsilon ϖ α := by
  rw [modalTraceEpsilon_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ div_pos (hϖ i) (Finset.mem_filter.mp hi).2
  · exact zero_lt_one

/-- For strictly positive volume weights `ϖ`, `modalTraceEpsilon ϖ α * α i ≤ ϖ i` holds at every
node `i : Fin Nv`. -/
theorem modalTraceEpsilon_mul_le {Nv : ℕ} {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i)
    (α : Fin Nv → ℝ) (i : Fin Nv) :
    modalTraceEpsilon ϖ α * α i ≤ ϖ i := by
  by_cases hαi : 0 < α i
  · have hmem : i ∈ Finset.univ.filter (fun j : Fin Nv ↦ 0 < α j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
    rw [modalTraceEpsilon_eq_inf' ϖ α ⟨i, hmem⟩]
    exact (le_div_iff₀ hαi).mp (Finset.inf'_le (fun j ↦ ϖ j / α j) hmem)
  · exact (mul_nonpos_of_nonneg_of_nonpos (modalTraceEpsilon_pos hϖ α).le
      (le_of_not_gt hαi)).trans (hϖ i).le

/-- Subtracting `modalTraceEpsilon ϖ α * α i` from positive weights `ϖ i` yields nonnegative
perturbed volume weights. -/
theorem sub_modalTraceEpsilon_mul_nonneg {Nv : ℕ} {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i)
    (α : Fin Nv → ℝ) (i : Fin Nv) :
    0 ≤ ϖ i - modalTraceEpsilon ϖ α * α i :=
  sub_nonneg.mpr (modalTraceEpsilon_mul_le hϖ α i)

/-- Scaling the volume weights `ϖ` by `c⁻¹` (`c > 0`) scales `modalTraceEpsilon` by `c⁻¹` whenever
`{i | 0 < α i}` is nonempty. -/
theorem modalTraceEpsilon_div_const {Nv : ℕ} (ϖ α : Fin Nv → ℝ) {c : ℝ} (hc : 0 < c)
    (h : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty) :
    modalTraceEpsilon (fun i ↦ ϖ i / c) α = modalTraceEpsilon ϖ α / c := by
  rw [modalTraceEpsilon_eq_inf' _ α h, modalTraceEpsilon_eq_inf' ϖ α h]
  apply le_antisymm
  · rw [le_div_iff₀ hc]
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' h (fun i ↦ ϖ i / α i)
    rw [hmin]
    have hmul := mul_le_mul_of_nonneg_right (Finset.inf'_le (fun i ↦ (ϖ i / c) / α i) hi₀) hc.le
    rwa [div_right_comm, div_mul_cancel₀ _ hc.ne'] at hmul
  · rw [Finset.le_inf'_iff]
    intro i hi
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (Finset.inf'_le (fun j ↦ ϖ j / α j) hi) hc.le

/-- When `{i | 0 < α i}` is nonempty and `ϖ > 0`, `(modalTraceEpsilon ϖ α)⁻¹` equals the maximum
of `α i / ϖ i` over `{i | 0 < α i}`. -/
theorem inv_modalTraceEpsilon_eq_sup'_filter {Nv : ℕ} {ϖ α : Fin Nv → ℝ}
    (hϖ : ∀ i : Fin Nv, 0 < ϖ i)
    (hpos : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty) :
    (modalTraceEpsilon ϖ α)⁻¹ =
      (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).sup' hpos (fun i ↦ α i / ϖ i) := by
  have hεpos : 0 < modalTraceEpsilon ϖ α := modalTraceEpsilon_pos hϖ α
  apply le_antisymm
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hpos (fun i ↦ ϖ i / α i)
    rw [modalTraceEpsilon_eq_inf' ϖ α hpos, hmin, inv_div]
    exact Finset.le_sup' (fun i ↦ α i / ϖ i) hi₀
  · rw [Finset.sup'_le_iff]
    intro i hi
    have hle : modalTraceEpsilon ϖ α ≤ ϖ i / α i := by
      rw [modalTraceEpsilon_eq_inf' ϖ α hpos]
      exact Finset.inf'_le (fun j ↦ ϖ j / α j) hi
    have hinv := inv_anti₀ hεpos hle
    rwa [inv_div] at hinv

/-- When `{i | 0 < α i}` is nonempty and `ϖ > 0`, the maximum of `α i / ϖ i` over `{i | 0 < α i}`
coincides with its maximum over all `i : Fin Nv`, because nonpositive ratios cannot exceed a
strictly positive ratio. -/
theorem inv_modalTraceEpsilon_eq_sup'_univ {Nv : ℕ} {ϖ α : Fin Nv → ℝ}
    (hϖ : ∀ i : Fin Nv, 0 < ϖ i)
    (hpos : (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty) :
    (modalTraceEpsilon ϖ α)⁻¹ = Finset.univ.sup' hNv (fun i ↦ α i / ϖ i) := by
  rw [inv_modalTraceEpsilon_eq_sup'_filter hϖ hpos]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    exact fun i _ ↦ Finset.le_sup' (fun j ↦ α j / ϖ j) (Finset.mem_univ i)
  · have ⟨i₀, hi₀⟩ := hpos
    have hpos_sup : 0 < (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).sup' hpos
        (fun i ↦ α i / ϖ i) :=
      (div_pos (Finset.mem_filter.mp hi₀).2 (hϖ i₀)).trans_le
        (Finset.le_sup' (fun i ↦ α i / ϖ i) hi₀)
    rw [Finset.sup'_le_iff]
    intro i _
    by_cases hαi : 0 < α i
    · exact Finset.le_sup' (fun j ↦ α j / ϖ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩)
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hαi) (hϖ i).le).trans hpos_sup.le

/-- For `β k = modalTraceEpsilon ϖ α * s k` with `s k > 0`, the surface-to-trace ratio `s k / β k`
equals `(modalTraceEpsilon ϖ α)⁻¹`. -/
theorem div_modalTraceEpsilon_mul_eq_inv {Nv Nf : ℕ} (ϖ α : Fin Nv → ℝ) {s : Fin Nf → ℝ}
    {k : Fin Nf} (hsk : 0 < s k) :
    s k / (modalTraceEpsilon ϖ α * s k) = (modalTraceEpsilon ϖ α)⁻¹ := by
  rw [div_mul_eq_div_div_swap, div_self hsk.ne', one_div]

end SplittingStep

/-! ### Discrete point-separating trace representation core -/

section PointSeparatingCore

variable {X : Type*} {Nv Nf : ℕ}

private def evalNodesLinearMap (P : Submodule ℝ (X → ℝ)) (y : Fin Nv → X) :
    P →ₗ[ℝ] (Fin Nv → ℝ) where
  toFun f i := (f : X → ℝ) (y i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_evalNodesLinearMap_eq_bot {P : Submodule ℝ (X → ℝ)} {y : Fin Nv → X}
    (hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0) :
    LinearMap.ker (evalNodesLinearMap P y) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  ext z
  exact congrFun (hsep f.1 f.2 fun i ↦ congrFun hf i) z

/-- If `Nv` quadrature nodes `y : Fin Nv → X` separate points of `P : Submodule ℝ (X → ℝ)`, then
`P` is automatically finite-dimensional over `ℝ` with `Module.finrank ℝ P ≤ Nv`. -/
theorem finiteDimensional_of_separating_nodes {P : Submodule ℝ (X → ℝ)} {y : Fin Nv → X}
    (hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0) :
    FiniteDimensional ℝ P ∧ Module.finrank ℝ P ≤ Nv := by
  have hinj : Function.Injective (evalNodesLinearMap P y) :=
    LinearMap.ker_eq_bot.mp (ker_evalNodesLinearMap_eq_bot hsep)
  refine ⟨FiniteDimensional.of_injective (evalNodesLinearMap P y) hinj, ?_⟩
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Point-Separating Trace Transfer**: if `y : Fin Nv → X` separates points of
`P : Submodule ℝ (X → ℝ)`, then for any trace points `x : Fin Nf → X` and weights
`s : Fin Nf → ℝ`, there exist volume transfer weights `α : Fin Nv → ℝ` such that
`∑ k, s k * f (x k) = ∑ i, α i * f (y i)` for all `f ∈ P`. -/
theorem exists_trace_transfer_of_separating {P : Submodule ℝ (X → ℝ)} {y : Fin Nv → X}
    (hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0)
    (x : Fin Nf → X) (s : Fin Nf → ℝ) :
    ∃ α : Fin Nv → ℝ, ∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, α i * f (y i) := by
  obtain ⟨L, hL⟩ :=
    (evalNodesLinearMap P y).exists_leftInverse_of_injective (ker_evalNodesLinearMap_eq_bot hsep)
  let φ : P →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ k : Fin Nf, s k * (f : X → ℝ) (x k)
      map_add' := fun f g ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  refine ⟨fun i ↦ φ (L (Pi.single i 1)), fun f hf ↦ ?_⟩
  have hLf : L (evalNodesLinearMap P y ⟨f, hf⟩) = ⟨f, hf⟩ := LinearMap.congr_fun hL ⟨f, hf⟩
  have hexpand : evalNodesLinearMap P y ⟨f, hf⟩ =
      ∑ i : Fin Nv, f (y i) • Pi.single i (1 : ℝ) := by
    ext i
    simp [evalNodesLinearMap, Pi.single_apply]
  have hφ : φ ⟨f, hf⟩ = ∑ i : Fin Nv, f (y i) * φ (L (Pi.single i 1)) := by
    rw [← hLf, hexpand, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul]
  simpa [φ, mul_comm] using hφ

/-- **Discrete Riesz Representer**: if `y : Fin Nv → X` separates points of
`P : Submodule ℝ (X → ℝ)` and `ϖ : Fin Nv → ℝ` is strictly positive, then for any trace points
`x : Fin Nf → X` and weights `s : Fin Nf → ℝ`, there exists a unique `g : P` such that
`∑ k, s k * f (x k) = ∑ i, ϖ i * f (y i) * g (y i)` for all `f ∈ P`. -/
theorem existsUnique_riesz_representer_of_separating {P : Submodule ℝ (X → ℝ)} {ϖ : Fin Nv → ℝ}
    (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {y : Fin Nv → X}
    (hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0)
    (x : Fin Nf → X) (s : Fin Nf → ℝ) :
    ∃! g : P, ∀ f ∈ P,
      ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, ϖ i * f (y i) * (g : X → ℝ) (y i) := by
  have hfd : FiniteDimensional ℝ P := (finiteDimensional_of_separating_nodes hsep).1
  let B : P →ₗ[ℝ] Module.Dual ℝ P :=
    { toFun := fun g ↦
        { toFun := fun f ↦ ∑ i : Fin Nv, ϖ i * (f : X → ℝ) (y i) * (g : X → ℝ) (y i)
          map_add' := fun f₁ f₂ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun g₁ g₂ ↦ by ext f; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext f
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hgg : B g g = 0 := by rw [hg]; rfl
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin Nv)),
        0 ≤ ϖ i * (g : X → ℝ) (y i) * (g : X → ℝ) (y i) := fun i _ ↦ by
      rw [mul_assoc]
      exact mul_nonneg (hϖ i).le (mul_self_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hgg
    have hy0 : ∀ i : Fin Nv, (g : X → ℝ) (y i) = 0 := fun i ↦ by
      rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left (hϖ i).ne'
      · exact h2
    ext z
    exact congrFun (hsep g.1 g.2 hy0) z
  have hbij : Function.Bijective B :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  let φ : Module.Dual ℝ P :=
    { toFun := fun f ↦ ∑ k : Fin Nf, s k * (f : X → ℝ) (x k)
      map_add' := fun f₁ f₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  obtain ⟨g, hg, huniq⟩ := hbij.existsUnique φ
  refine ⟨g, fun f hf ↦ (LinearMap.congr_fun hg ⟨f, hf⟩).symm, fun g' hg' ↦ huniq g' ?_⟩
  ext ⟨f, hf⟩
  exact (hg' f hf).symm

private lemma sum_trace_transfer_eq_sum {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P)
    {y : Fin Nv → X} {x : Fin Nf → X} {s : Fin Nf → ℝ} {α : Fin Nv → ℝ}
    (hα : ∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, α i * f (y i)) :
    ∑ i : Fin Nv, α i = ∑ k : Fin Nf, s k := by
  simpa using (hα 1 h1).symm

/-- If `1 ∈ P`, `Nf ≥ 1` (`[Nonempty (Fin Nf)]`), and `s > 0`, any trace-transfer vector `α` on `P`
has strictly positive sum and therefore at least one strictly positive entry `0 < α i`. -/
theorem exists_pos_of_trace_transfer [Nonempty (Fin Nf)] {P : Submodule ℝ (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ P) {y : Fin Nv → X} {x : Fin Nf → X} {s : Fin Nf → ℝ}
    (hs : ∀ k : Fin Nf, 0 < s k) {α : Fin Nv → ℝ}
    (hα : ∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, α i * f (y i)) :
    0 < ∑ i : Fin Nv, α i ∧ ∃ i : Fin Nv, 0 < α i := by
  have hsum : 0 < ∑ i : Fin Nv, α i := by
    rw [sum_trace_transfer_eq_sum h1 hα]
    exact Finset.sum_pos (fun k _ ↦ hs k) Finset.univ_nonempty
  refine ⟨hsum, ?_⟩
  by_contra hall
  push Not at hall
  exact not_le_of_gt hsum (Finset.sum_nonpos fun i _ ↦ hall i)

/-- **Algebraic Convex Trace Quadrature Splitting**: on a nonempty carrier `X`, if `1 ∈ P`,
`ϖ : Fin Nv → ℝ` is positive, and `y : Fin Nv → X` separates points of `P`, then for any trace
nodes `x : Fin Nf → X` and positive weights `s : Fin Nf → ℝ` there exist `α : Fin Nv → ℝ` and
`ε > 0` such that `ν i = ϖ i / (∑ j, ϖ j) - ε * α i ≥ 0` and `β k = ε * s k > 0` sum to `1` and
reproduce the normalized `ϖ`-average on `P`. -/
theorem exists_convex_trace_quadrature_of_separating [Nonempty X] {P : Submodule ℝ (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ P) {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {y : Fin Nv → X}
    (hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0)
    (x : Fin Nf → X) {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) :
    ∃ (α : Fin Nv → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, α i * f (y i)) ∧
      (∀ i : Fin Nv, 0 ≤ ϖ i / (∑ j : Fin Nv, ϖ j) - ε * α i) ∧
      (∀ k : Fin Nf, 0 < ε * s k) ∧
      ((∑ i : Fin Nv, (ϖ i / (∑ j : Fin Nv, ϖ j) - ε * α i)) +
        ∑ k : Fin Nf, ε * s k = 1) ∧
      ∀ f ∈ P, (∑ j : Fin Nv, ϖ j)⁻¹ * ∑ i : Fin Nv, ϖ i * f (y i) =
        (∑ i : Fin Nv, (ϖ i / (∑ j : Fin Nv, ϖ j) - ε * α i) * f (y i)) +
          ∑ k : Fin Nf, (ε * s k) * f (x k) := by
  have hNv : (Finset.univ : Finset (Fin Nv)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h10 : (1 : X → ℝ) = 0 := hsep 1 h1 fun i ↦
      False.elim (Finset.notMem_empty i (hempty ▸ Finset.mem_univ i))
    obtain ⟨z₀⟩ := ‹Nonempty X›
    exact one_ne_zero (congrFun h10 z₀)
  have hϖ_sum_pos : 0 < ∑ j : Fin Nv, ϖ j := Finset.sum_pos (fun j _ ↦ hϖ j) hNv
  let ϖNorm : Fin Nv → ℝ := fun i ↦ ϖ i / ∑ j : Fin Nv, ϖ j
  have hϖNorm_pos : ∀ i : Fin Nv, 0 < ϖNorm i := fun i ↦ div_pos (hϖ i) hϖ_sum_pos
  obtain ⟨α, hα⟩ := exists_trace_transfer_of_separating hsep x s
  let ε := modalTraceEpsilon ϖNorm α
  have hε : 0 < ε := modalTraceEpsilon_pos hϖNorm_pos α
  have hexact : ∀ f ∈ P, (∑ j : Fin Nv, ϖ j)⁻¹ * ∑ i : Fin Nv, ϖ i * f (y i) =
      (∑ i : Fin Nv, (ϖNorm i - ε * α i) * f (y i)) + ∑ k : Fin Nf, (ε * s k) * f (x k) := by
    intro f hf
    have htr := congrArg (ε * ·) (hα f hf)
    simp only [Finset.mul_sum, ← mul_assoc] at htr
    have hnorm : (∑ j : Fin Nv, ϖ j)⁻¹ * ∑ i : Fin Nv, ϖ i * f (y i) =
        ∑ i : Fin Nv, ϖNorm i * f (y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [ϖNorm]; ring
    have hsplit : ∑ i : Fin Nv, (ϖNorm i - ε * α i) * f (y i) =
        (∑ i : Fin Nv, ϖNorm i * f (y i)) - ∑ i : Fin Nv, ε * α i * f (y i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
    rw [hnorm, hsplit, ← htr, sub_add_cancel]
  refine ⟨α, ε, hε, hα, fun i ↦ sub_modalTraceEpsilon_mul_nonneg hϖNorm_pos α i,
    fun k ↦ mul_pos hε (hs k), ?_, hexact⟩
  simpa [inv_mul_cancel₀ hϖ_sum_pos.ne'] using (hexact 1 h1).symm

end PointSeparatingCore

/-! ### Repaired measure-theoretic existence of cell-average trace quadrature -/

section MeasureExistence

/-- If `μ : Measure E` is positive on nonempty open sets and `κ : Set E` is measurable with
`κ ⊆ closure (interior κ)`, then the subtype measure `Measure.comap Subtype.val μ` on `κ` is also
an `IsOpenPosMeasure`. -/
theorem isOpenPosMeasure_comap_subtype_of_subset_closure_interior {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    {κ : Set E} (hκ : MeasurableSet κ) (hreg : κ ⊆ closure (interior κ)) :
    (Measure.comap (Subtype.val : κ → E) μ).IsOpenPosMeasure where
  open_pos U hU hne := by
    rw [(MeasurableEmbedding.subtype_coe hκ).comap_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨⟨z, hzκ⟩, hzV⟩ := hne
    have hVint_pos : 0 < μ (V ∩ interior κ) :=
      (hV.inter isOpen_interior).measure_pos μ (mem_closure_iff.mp (hreg hzκ) V hV hzV)
    have hsub : V ∩ interior κ ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set κ) :=
      fun w ⟨hwV, hw_int⟩ ↦ ⟨⟨w, interior_subset hw_int⟩, hwV, rfl⟩
    exact (hVint_pos.trans_le (measure_mono hsub)).ne'

/-- Regular compact domains `κ ⊆ EuclideanSpace ℝ (Fin d)` satisfying `closure (interior κ) = κ`
and `(interior κ).Nonempty` have an open-positive Lebesgue subtype measure together with
`volume κ ≠ 0` and `volume κ ≠ ⊤`. -/
theorem isOpenPosMeasure_comap_volume_and_ne_zero_ne_top {d : ℕ}
    {κ : Set (EuclideanSpace ℝ (Fin d))} (hκ : IsCompact κ)
    (hreg : closure (interior κ) = κ) (hint : (interior κ).Nonempty) :
    (Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure ∧
      volume κ ≠ 0 ∧ volume κ ≠ ⊤ :=
  ⟨isOpenPosMeasure_comap_subtype_of_subset_closure_interior volume hκ.isClosed.measurableSet
      hreg.symm.subset,
    (volume.measure_pos_of_nonempty_interior hint).ne',
    hκ.measure_lt_top.ne⟩

private lemma integrable_continuousMap_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : C(X, ℝ)) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image f.continuous.norm).isBounded.subset_closedBall 0
  refine Integrable.mono' (integrable_const C) f.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using hC ⟨x, Set.mem_univ x, rfl⟩

/-- On a compact `OpensMeasurableSpace` equipped with a finite `IsOpenPosMeasure`, any finite
quadrature rule exact on products `f * g` (`f, g ∈ P`) separates points of `P` and forces
`FiniteDimensional ℝ P`. -/
theorem separatesPoints_of_exact_mul_quadrature {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {P : Submodule ℝ C(X, ℝ)} {Nv : ℕ} {ϖ : Fin Nv → ℝ} {y : Fin Nv → X}
    (hexact : ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : X, f z * g z ∂μ = ∑ i : Fin Nv, ϖ i * f (y i) * g (y i)) :
    (∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0) ∧ FiniteDimensional ℝ P := by
  have hsep : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0 := by
    intro f hf hy
    have hsum0 : ∫ z : X, f z * f z ∂μ = 0 := by
      rw [hexact f hf f hf]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hy i]
    have hae : (fun z : X ↦ f z * f z) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _)
        (integrable_continuousMap_of_compact (f * f))).mp hsum0
    have hzero : (fun z : X ↦ f z * f z) = 0 :=
      μ.eq_of_ae_eq hae (f.continuous.mul f.continuous) continuous_const
    ext z
    exact mul_self_eq_zero.mp (congrFun hzero z)
  let coeLM : C(X, ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f ↦ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsep_fn : ∀ g ∈ P.map coeLM, (∀ i : Fin Nv, g (y i) = 0) → g = 0 := by
    rintro _ ⟨f, hf, rfl⟩ hy
    exact congrArg coeLM (hsep f hf hy)
  have hfd_map : FiniteDimensional ℝ (P.map coeLM) :=
    (finiteDimensional_of_separating_nodes hsep_fn).1
  have hinj_res : Function.Injective (coeLM.restrict (p := P) (q := P.map coeLM)
      (fun _ hf ↦ Submodule.mem_map_of_mem hf)) := by
    intro f₁ f₂ h
    ext z
    exact congrFun (congrArg Subtype.val h) z
  exact ⟨hsep, FiniteDimensional.of_injective _ hinj_res⟩

/-- **Existence of Cell-Average Trace Quadrature on Compact Open-Positive Spaces**: on a nonempty
compact space `X` with a finite `IsOpenPosMeasure` `μ`, if `P : Submodule ℝ C(X, ℝ)` contains `1`
and `(ϖ, y)` (`ϖ > 0`) integrates all products in `P` exactly, then for any trace nodes
`x : Fin Nf → X` and positive weights `s : Fin Nf → ℝ` there exist `α : Fin Nv → ℝ` and `ε > 0`
yielding nonnegative volume weights `ν i = ϖ i / μ.real Set.univ - ε * α i ≥ 0` and positive trace
weights `β k = ε * s k > 0` summing to `1` and integrating `⨍ z, f z ∂μ` exactly on `P`. -/
theorem exists_average_trace_quadrature_of_isOpenPosMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {P : Submodule ℝ C(X, ℝ)} (h1 : (1 : C(X, ℝ)) ∈ P)
    {Nv Nf : ℕ} {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {y : Fin Nv → X}
    (hexact : ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : X, f z * g z ∂μ = ∑ i : Fin Nv, ϖ i * f (y i) * g (y i))
    (x : Fin Nf → X) {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) :
    ∃ (α : Fin Nv → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) = ∑ i : Fin Nv, α i * f (y i)) ∧
      (∀ i : Fin Nv, 0 ≤ ϖ i / μ.real Set.univ - ε * α i) ∧
      (∀ k : Fin Nf, 0 < ε * s k) ∧
      ((∑ i : Fin Nv, (ϖ i / μ.real Set.univ - ε * α i)) + ∑ k : Fin Nf, ε * s k = 1) ∧
      ∀ f ∈ P, ⨍ z : X, f z ∂μ =
        (∑ i : Fin Nv, (ϖ i / μ.real Set.univ - ε * α i) * f (y i)) +
          ∑ k : Fin Nf, (ε * s k) * f (x k) := by
  have hsepC : ∀ f ∈ P, (∀ i : Fin Nv, f (y i) = 0) → f = 0 :=
    (separatesPoints_of_exact_mul_quadrature hexact).1
  let coeLM : C(X, ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f ↦ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1_map : (1 : X → ℝ) ∈ P.map coeLM := ⟨1, h1, rfl⟩
  have hsep_map : ∀ g ∈ P.map coeLM, (∀ i : Fin Nv, g (y i) = 0) → g = 0 := by
    rintro _ ⟨f, hf, rfl⟩ hy
    exact congrArg coeLM (hsepC f hf hy)
  obtain ⟨α, ε, hε, hα, hν, hβ, hsum1, havg_fn⟩ :=
    exists_convex_trace_quadrature_of_separating h1_map hϖ hsep_map x hs
  have hvol_eq : ∑ j : Fin Nv, ϖ j = μ.real Set.univ := by simpa using (hexact 1 h1 1 h1).symm
  rw [hvol_eq] at hν hsum1 havg_fn
  refine ⟨α, ε, hε, fun f hf ↦ hα f ⟨f, hf, rfl⟩, hν, hβ, hsum1, fun f hf ↦ ?_⟩
  have hf1 := hexact f hf 1 h1
  simp only [ContinuousMap.one_apply, mul_one] at hf1
  rw [average_eq, smul_eq_mul, hf1]
  exact havg_fn f ⟨f, hf, rfl⟩

/-- **Repaired Cell-Average Trace Quadrature on Compact Euclidean Subsets**:
for any compact `κ : Set (EuclideanSpace ℝ (Fin d))` and Borel
measure `μ` with `μ κ ≠ 0`, `μ κ ≠ ⊤`, and `[(Measure.comap Subtype.val μ).IsOpenPosMeasure]`, if
`1 ∈ P` and `(ϖ, y)` (`ϖ > 0`) integrates products in `P : Submodule ℝ C(κ, ℝ)` exactly against
`Measure.comap Subtype.val μ`, then for any trace points `x : Fin Nf → κ` and positive weights
`s : Fin Nf → ℝ`, there exist `ν : Fin Nv → ℝ`, `β : Fin Nf → ℝ`, and `ε > 0` (`β k = ε * s k`)
satisfying `ν ≥ 0`, `β > 0`, `∑ ν + ∑ β = 1`, and exact cell-average integration on `P`. -/
theorem exists_cellAverage_trace_quadrature {d Nv Nf : ℕ}
    {κ : Set (EuclideanSpace ℝ (Fin d))} (hκ : IsCompact κ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ0 : μ κ ≠ 0) (hμtop : μ κ ≠ ⊤)
    [(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) μ).IsOpenPosMeasure]
    {P : Submodule ℝ C(κ, ℝ)} (h1 : (1 : C(κ, ℝ)) ∈ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {y : Fin Nv → κ}
    (hexact : ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : κ, f z * g z ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) μ) =
        ∑ i : Fin Nv, ϖ i * f (y i) * g (y i))
    (x : Fin Nf → κ) {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) :
    ∃ (ν : Fin Nv → ℝ) (β : Fin Nf → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ k : Fin Nf, β k = ε * s k) ∧
      (∀ i : Fin Nv, 0 ≤ ν i) ∧
      (∀ k : Fin Nf, 0 < β k) ∧
      (∑ i : Fin Nv, ν i + ∑ k : Fin Nf, β k = 1) ∧
      ∀ f ∈ P,
        ⨍ z : κ, f z ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) μ) =
          ∑ i : Fin Nv, ν i * f (y i) + ∑ k : Fin Nf, β k * f (x k) := by
  have hcomp : CompactSpace κ := isCompact_iff_compactSpace.mp hκ
  have hne : Nonempty κ := by
    rw [nonempty_subtype]
    exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hμ0 (by rw [hempty, measure_empty])
  let μκ : Measure κ := Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) μ
  have hμκ_univ : μκ Set.univ = μ κ := by
    rw [(MeasurableEmbedding.subtype_coe hκ.isClosed.measurableSet).comap_apply]
    simp
  have hfin : IsFiniteMeasure μκ := ⟨by rw [hμκ_univ]; exact hμtop.lt_top⟩
  obtain ⟨α, ε, hε, _, hν, hβ, hsum1, havg⟩ :=
    exists_average_trace_quadrature_of_isOpenPosMeasure μκ h1 hϖ hexact x hs
  exact ⟨fun i ↦ ϖ i / μκ.real Set.univ - ε * α i, fun k ↦ ε * s k, ε, hε, fun _ ↦ rfl,
    hν, hβ, hsum1, havg⟩

/-- **Lebesgue Specialization on Regular Compact Cells**: if `κ : Set (EuclideanSpace ℝ (Fin d))`
is compact with `closure (interior κ) = κ` and `(interior κ).Nonempty`, `1 ∈ P`, and `(ϖ, y)`
(`ϖ > 0`) integrates all products in `P : Submodule ℝ C(κ, ℝ)` exactly with respect to Lebesgue
measure on `κ`, then for any trace points `x : Fin Nf → κ` and positive surface weights
`s : Fin Nf → ℝ` there exist `ν ≥ 0`, `β > 0`, and `ε > 0` (`β k = ε * s k`) summing to `1` and
reproducing the Lebesgue cell average on `P`. -/
theorem exists_cellAverage_trace_quadrature_volume {d Nv Nf : ℕ}
    {κ : Set (EuclideanSpace ℝ (Fin d))} (hκ : IsCompact κ)
    (hreg : closure (interior κ) = κ) (hint : (interior κ).Nonempty)
    {P : Submodule ℝ C(κ, ℝ)} (h1 : (1 : C(κ, ℝ)) ∈ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {y : Fin Nv → κ}
    (hexact : ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : κ, f z * g z
        ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) volume) =
          ∑ i : Fin Nv, ϖ i * f (y i) * g (y i))
    (x : Fin Nf → κ) {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) :
    ∃ (ν : Fin Nv → ℝ) (β : Fin Nf → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ k : Fin Nf, β k = ε * s k) ∧
      (∀ i : Fin Nv, 0 ≤ ν i) ∧
      (∀ k : Fin Nf, 0 < β k) ∧
      (∑ i : Fin Nv, ν i + ∑ k : Fin Nf, β k = 1) ∧
      ∀ f ∈ P,
        ⨍ z : κ, f z ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin d)) volume) =
          ∑ i : Fin Nv, ν i * f (y i) + ∑ k : Fin Nf, β k * f (x k) := by
  obtain ⟨hop, h0, htop⟩ := isOpenPosMeasure_comap_volume_and_ne_zero_ne_top hκ hreg hint
  exact @exists_cellAverage_trace_quadrature d Nv Nf κ hκ volume h0 htop hop P h1 ϖ hϖ y hexact
    x s hs

end MeasureExistence

/-! ### Sharpness counterexample for compact domains with isolated points -/

section IsolatedPointCounterexample

private noncomputable def realToEuclidOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv :=
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private noncomputable def isolatedCompactSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  realToEuclidOne '' (Set.Icc (0 : ℝ) 1 ∪ {2})

private lemma isCompact_isolatedCompactSet : IsCompact isolatedCompactSet :=
  (isCompact_Icc.union isCompact_singleton).image realToEuclidOne.continuous

private noncomputable def charAtTwo : C(isolatedCompactSet, ℝ) where
  toFun z := if 3 / 2 < realToEuclidOne.symm z.1 then 1 else 0
  continuous_toFun := by
    let coord : isolatedCompactSet → ℝ := fun z ↦ realToEuclidOne.symm z.1
    have hcoord : Continuous coord :=
      realToEuclidOne.symm.continuous.comp continuous_subtype_val
    have hcover : (Set.univ : Set isolatedCompactSet) ⊆
        coord ⁻¹' Set.Iio (3 / 2 : ℝ) ∪ coord ⁻¹' Set.Ioi (3 / 2 : ℝ) := by
      rintro ⟨_, ⟨t, ht | ht, rfl⟩⟩ _
      · left
        simp only [Set.mem_preimage, coord, LinearIsometryEquiv.symm_apply_apply, Set.mem_Iio]
        linarith [ht.2]
      · right
        simp only [Set.mem_preimage, coord, LinearIsometryEquiv.symm_apply_apply, Set.mem_Ioi,
          Set.mem_singleton_iff.mp ht]
        norm_num
    rw [continuous_iff_continuousAt]
    intro z
    rcases hcover (Set.mem_univ z) with hz | hz
    · have hnhds : coord ⁻¹' Set.Iio (3 / 2 : ℝ) ∈ nhds z :=
        (isOpen_Iio.preimage hcoord).mem_nhds hz
      have hev : (fun w : isolatedCompactSet ↦ if 3 / 2 < coord w then (1 : ℝ) else 0) =ᶠ[nhds z]
          fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem hnhds fun w hw ↦
          ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_gt hw hlt).elim
      exact continuousAt_const.congr hev.symm
    · have hnhds : coord ⁻¹' Set.Ioi (3 / 2 : ℝ) ∈ nhds z :=
        (isOpen_Ioi.preimage hcoord).mem_nhds hz
      have hev : (fun w : isolatedCompactSet ↦ if 3 / 2 < coord w then (1 : ℝ) else 0) =ᶠ[nhds z]
          fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem hnhds fun w hw ↦
          ite_eq_left_iff.mpr fun hnlt ↦ (hnlt hw).elim
      exact continuousAt_const.congr hev.symm

/-- **Counterexample to Unguarded Compact-Domain Trace Quadrature (`Erratum A`)**:
on `EuclideanSpace ℝ (Fin 1)`, there exists a compact set `κ` (`[0, 1] ∪ {2}`) with
`volume κ = 1`, a `2`-dimensional subspace `P : Submodule ℝ C(κ, ℝ)` containing `1`, a `1`-node
positive quadrature `(y 0 = 1/2, ϖ 0 = 1)` exact on all products `f * g` (`f, g ∈ P`), and a
boundary node `x 0 = 2 ∈ κ` for which NO `ν : Fin 1 → ℝ` (`0 ≤ ν 0`) and `β : Fin 1 → ℝ`
(`0 < β 0`) can reproduce the cell average on `P`. -/
theorem not_exists_trace_quadrature_compact_isolated_point :
    ∃ (κ : Set (EuclideanSpace ℝ (Fin 1))) (P : Submodule ℝ C(κ, ℝ))
      (ϖ : Fin 1 → ℝ) (y : Fin 1 → κ) (x : Fin 1 → κ),
      IsCompact κ ∧ volume κ ≠ 0 ∧ volume κ ≠ ⊤ ∧
      FiniteDimensional ℝ P ∧ (1 : C(κ, ℝ)) ∈ P ∧ (∀ i : Fin 1, 0 < ϖ i) ∧
      (∀ f ∈ P, ∀ g ∈ P,
        ∫ z : κ, f z * g z
          ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin 1)) volume) =
            ∑ i : Fin 1, ϖ i * f (y i) * g (y i)) ∧
      ¬ ∃ (ν : Fin 1 → ℝ) (β : Fin 1 → ℝ),
        (∀ i : Fin 1, 0 ≤ ν i) ∧ (∀ k : Fin 1, 0 < β k) ∧
        ∀ f ∈ P,
          ⨍ z : κ, f z
            ∂(Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin 1)) volume) =
              ∑ i : Fin 1, ν i * f (y i) + ∑ k : Fin 1, β k * f (x k) := by
  let κ := isolatedCompactSet
  let P : Submodule ℝ C(κ, ℝ) := Submodule.span ℝ {(1 : C(κ, ℝ)), charAtTwo}
  let ϖ : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → κ := fun _ ↦
    ⟨realToEuclidOne (1 / 2), ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  let x : Fin 1 → κ := fun _ ↦ ⟨realToEuclidOne 2, ⟨2, Or.inr rfl, rfl⟩⟩
  let μκ : Measure κ := Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin 1)) volume
  have hκ_comp : IsCompact κ := isCompact_isolatedCompactSet
  have hmp : MeasurePreserving realToEuclidOne volume volume := realToEuclidOne.measurePreserving
  have hemb : MeasurableEmbedding realToEuclidOne :=
    realToEuclidOne.toHomeomorph.measurableEmbedding
  have hvol_Icc : volume (realToEuclidOne '' Set.Icc (0 : ℝ) 1) = 1 := by
    rw [← hmp.measure_preimage (hemb.measurableSet_image' measurableSet_Icc).nullMeasurableSet,
      realToEuclidOne.injective.preimage_image, Real.volume_Icc]
    norm_num
  have hvol_κ : volume κ = 1 := by
    have hunion : κ = {realToEuclidOne 2} ∪ realToEuclidOne '' Set.Icc (0 : ℝ) 1 := by
      rw [show κ = realToEuclidOne '' (Set.Icc (0 : ℝ) 1 ∪ {2}) from rfl,
        Set.image_union, Set.image_singleton, Set.union_comm]
    rw [hunion]
    apply le_antisymm
    · exact (measure_union_le _ _).trans
        (by rw [measure_singleton, hvol_Icc, zero_add])
    · exact hvol_Icc ▸ measure_mono Set.subset_union_right
  have hμκ_univ : μκ Set.univ = 1 := by
    rw [(MeasurableEmbedding.subtype_coe hκ_comp.isClosed.measurableSet).comap_apply]
    simpa using hvol_κ
  have hx_singleton_null : μκ {x 0} = 0 := by
    rw [(MeasurableEmbedding.subtype_coe hκ_comp.isClosed.measurableSet).comap_apply]
    simp [measure_singleton]
  have hae_eq_y0 : ∀ f ∈ P, (fun z : κ ↦ f z) =ᵐ[μκ] fun _ ↦ f (y 0) := by
    intro f hf
    have hconst_on_Icc : ∀ h ∈ P, ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        h ⟨realToEuclidOne t, ⟨t, Or.inl ht, rfl⟩⟩ = h (y 0) := by
      intro h hh t ht
      induction hh using Submodule.span_induction with
      | mem g hg =>
        rcases hg with rfl | rfl
        · rfl
        · simp only [charAtTwo, ContinuousMap.coe_mk, LinearIsometryEquiv.symm_apply_apply, y]
          rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge ht.2 (by linarith)).elim,
            ite_eq_right_iff.mpr fun hlt ↦ by norm_num at hlt]
      | zero => rfl
      | add g₁ g₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | smul c g _ ih => simp [ih]
    have hsub : {z : κ | f z ≠ f (y 0)} ⊆ {x 0} := by
      rintro ⟨_, ⟨t, ht | ht, rfl⟩⟩ hz
      · exact False.elim (hz (hconst_on_Icc f hf t ht))
      · ext; simp [x, Set.mem_singleton_iff.mp ht]
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{x 0}ᶜ, mem_ae_iff.mpr (by simpa using hx_singleton_null),
        fun z hz ↦ Classical.not_not.mp fun hne ↦ hz (hsub hne)⟩
  have h1P : (1 : C(κ, ℝ)) ∈ P := Submodule.subset_span (Set.mem_insert _ _)
  have hcharP : charAtTwo ∈ P :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hfd : FiniteDimensional ℝ P :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton charAtTwo |>.insert 1)
  refine ⟨κ, P, ϖ, y, x, hκ_comp, by rw [hvol_κ]; exact one_ne_zero,
    by rw [hvol_κ]; exact ENNReal.one_ne_top, hfd, h1P, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro f hf g hg
    have hae_fg : (fun z : κ ↦ f z * g z) =ᵐ[μκ] fun _ ↦ f (y 0) * g (y 0) :=
      (hae_eq_y0 f hf).mp ((hae_eq_y0 g hg).mono fun _ hgz hfz ↦ by
        dsimp only at hgz hfz ⊢; rw [hfz, hgz])
    rw [show Measure.comap (Subtype.val : κ → EuclideanSpace ℝ (Fin 1)) volume = μκ from rfl,
      integral_congr_ae hae_fg, integral_const, smul_eq_mul]
    have hreal1 : μκ.real Set.univ = 1 := by simp [Measure.real, hμκ_univ]
    simp [hreal1, ϖ]
  · rintro ⟨ν, β, _, hβ, hquad⟩
    have htest := hquad charAtTwo hcharP
    have hy_char : charAtTwo (y 0) = 0 := by simp [charAtTwo, y]; norm_num
    have hx_char : charAtTwo (x 0) = 1 := by simp [charAtTwo, x]; norm_num
    have havg_char : ⨍ z : κ, charAtTwo z ∂μκ = 0 := by
      rw [average_eq, integral_congr_ae (hae_eq_y0 charAtTwo hcharP), hy_char, integral_const,
        smul_zero, smul_zero]
    rw [havg_char, Fin.sum_univ_one, Fin.sum_univ_one, hy_char, hx_char, mul_zero, zero_add,
      mul_one] at htest
    exact (hβ 0).ne htest

end IsolatedPointCounterexample

/-! ### Modal orthonormal basis formula and CFL surface-to-trace ratio -/

section ModalQuadrature

/-- Modal trace-transfer weight `α_i = ϖ_i * ∑_j ∑_k s_k * φ_j(x_k) * φ_j(y_i)` associated with
volume weights `ϖ`, modal basis functions `φ`, surface weights `s`, trace points `x`, and volume
points `y`. -/
noncomputable def modalTraceAlpha {X : Type*} {Nv Np Nf : ℕ} (ϖ : Fin Nv → ℝ)
    (φ : Fin Np → X → ℝ) (s : Fin Nf → ℝ) (x : Fin Nf → X) (y : Fin Nv → X) (i : Fin Nv) : ℝ :=
  ϖ i * ∑ j : Fin Np, ∑ k : Fin Nf, s k * φ j (x k) * φ j (y i)

/-- Definitional unfolding of `modalTraceAlpha` as a function of the volume node index `i`. -/
theorem modalTraceAlpha_def {X : Type*} {Nv Np Nf : ℕ} (ϖ : Fin Nv → ℝ)
    (φ : Fin Np → X → ℝ) (s : Fin Nf → ℝ) (x : Fin Nf → X) (y : Fin Nv → X) :
    modalTraceAlpha ϖ φ s x y =
      fun i ↦ ϖ i * ∑ j : Fin Np, ∑ k : Fin Nf, s k * φ j (x k) * φ j (y i) := rfl

/-- Pointwise evaluation formula for `modalTraceAlpha` at volume node `i : Fin Nv`. -/
@[simp, grind =]
theorem modalTraceAlpha_apply {X : Type*} {Nv Np Nf : ℕ} (ϖ : Fin Nv → ℝ)
    (φ : Fin Np → X → ℝ) (s : Fin Nf → ℝ) (x : Fin Nf → X) (y : Fin Nv → X) (i : Fin Nv) :
    modalTraceAlpha ϖ φ s x y i =
      ϖ i * ∑ j : Fin Np, ∑ k : Fin Nf, s k * φ j (x k) * φ j (y i) := rfl

/-- **Modal Orthonormal Trace Transfer (Discrete Form)**: if `b : Module.Basis (Fin Np) ℝ P` is
orthonormal with respect to the discrete `ϖ`-weighted inner product at `y : Fin Nv → X`, then
`modalTraceAlpha` transfers any weighted surface sum `∑ k, s k * f (x k)` to the volume nodes `y`
for every `f ∈ P`. -/
theorem sum_mul_eq_sum_modalTraceAlpha_of_orthonormal {X : Type*} {Nv Np Nf : ℕ}
    {P : Submodule ℝ (X → ℝ)} (b : Module.Basis (Fin Np) ℝ P) {ϖ : Fin Nv → ℝ} {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    (s : Fin Nf → ℝ) (x : Fin Nf → X) :
    ∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) =
      ∑ r : Fin Nv, modalTraceAlpha ϖ (fun j z ↦ (b j : X → ℝ) z) s x y r * f (y r) := by
  intro f hf
  let c : Fin Np → ℝ := b.repr ⟨f, hf⟩
  have hval : ∀ z : X, f z = ∑ m : Fin Np, c m * (b m : X → ℝ) z := fun z ↦ by
    have hsum := congrArg (fun g : P ↦ (g : X → ℝ) z) (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum, Finset.sum_apply] at hsum
    simpa only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using hsum.symm
  have hrhs : ∑ r : Fin Nv, modalTraceAlpha ϖ (fun j z ↦ (b j : X → ℝ) z) s x y r * f (y r) =
      ∑ j : Fin Np, ∑ m : Fin Np,
        (∑ k : Fin Nf, s k * (b j : X → ℝ) (x k)) * c m *
          ∑ r : Fin Nv, ϖ r * (b j : X → ℝ) (y r) * (b m : X → ℝ) (y r) := by
    calc
      ∑ r : Fin Nv, modalTraceAlpha ϖ (fun j z ↦ (b j : X → ℝ) z) s x y r * f (y r)
          = ∑ r : Fin Nv, ∑ j : Fin Np, ∑ m : Fin Np,
              (∑ k : Fin Nf, s k * (b j : X → ℝ) (x k)) * c m *
                (ϖ r * (b j : X → ℝ) (y r) * (b m : X → ℝ) (y r)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hmul_j : ϖ r * ∑ j : Fin Np, ∑ k : Fin Nf,
                s k * (b j : X → ℝ) (x k) * (b j : X → ℝ) (y r) =
                ∑ j : Fin Np, ϖ r * ∑ k : Fin Nf,
                  s k * (b j : X → ℝ) (x k) * (b j : X → ℝ) (y r) := Finset.mul_sum _ _ _
            rw [modalTraceAlpha_apply, hval (y r), hmul_j, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin Np, ∑ r : Fin Nv, ∑ m : Fin Np,
            (∑ k : Fin Nf, s k * (b j : X → ℝ) (x k)) * c m *
              (ϖ r * (b j : X → ℝ) (y r) * (b m : X → ℝ) (y r)) := Finset.sum_comm
      _ = ∑ j : Fin Np, ∑ m : Fin Np,
            (∑ k : Fin Nf, s k * (b j : X → ℝ) (x k)) * c m *
              ∑ r : Fin Nv, ϖ r * (b j : X → ℝ) (y r) * (b m : X → ℝ) (y r) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  simp_rw [hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    ∑ k : Fin Nf, s k * f (x k)
        = ∑ k : Fin Nf, ∑ j : Fin Np, s k * (c j * (b j : X → ℝ) (x k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hval (x k), Finset.mul_sum]
    _ = ∑ j : Fin Np, ∑ k : Fin Nf, s k * (c j * (b j : X → ℝ) (x k)) := Finset.sum_comm
    _ = ∑ j : Fin Np, (∑ k : Fin Nf, s k * (b j : X → ℝ) (x k)) * c j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Modal Orthonormal Trace Transfer (Continuous Integral Form)**: given a basis
`b : Module.Basis (Fin Np) ℝ P` of `P : Submodule ℝ C(X, ℝ)` that is `L²(μ)`-orthonormal and a
volume quadrature `(ϖ, y)` exact on products in `P`, `modalTraceAlpha` transfers every weighted
surface sum `∑ k, s k * f (x k)` to the volume nodes `y`. -/
theorem sum_mul_eq_sum_modalTraceAlpha_of_integral_orthonormal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {Nv Np Nf : ℕ} {P : Submodule ℝ C(X, ℝ)}
    (b : Module.Basis (Fin Np) ℝ P) {ϖ : Fin Nv → ℝ} {y : Fin Nv → X}
    (hexact : ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : X, f z * g z ∂μ = ∑ r : Fin Nv, ϖ r * f (y r) * g (y r))
    (hortho : ∀ i j : Fin Np,
      ∫ z : X, (b i : C(X, ℝ)) z * (b j : C(X, ℝ)) z ∂μ = if i = j then 1 else 0)
    (s : Fin Nf → ℝ) (x : Fin Nf → X) :
    ∀ f ∈ P, ∑ k : Fin Nf, s k * f (x k) =
      ∑ r : Fin Nv, modalTraceAlpha ϖ (fun j z ↦ (b j : C(X, ℝ)) z) s x y r * f (y r) := by
  let coeLM : C(X, ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f ↦ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective coeLM := fun f g h ↦ by ext z; exact congrFun h z
  let bMap : Module.Basis (Fin Np) ℝ (P.map coeLM) := b.map (P.equivMapOfInjective coeLM hinj)
  have hb_eq : (fun j z ↦ (bMap j : X → ℝ) z) = fun j z ↦ (b j : C(X, ℝ)) z := rfl
  have hortho_disc : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (bMap i : X → ℝ) (y r) * (bMap j : X → ℝ) (y r) =
        if i = j then 1 else 0 := fun i j ↦ by
    change ∑ r : Fin Nv, ϖ r * (b i : C(X, ℝ)) (y r) * (b j : C(X, ℝ)) (y r) = _
    rw [← hexact (b i) (b i).2 (b j) (b j).2, hortho i j]
  intro f hf
  rw [← hb_eq]
  exact sum_mul_eq_sum_modalTraceAlpha_of_orthonormal bMap hortho_disc s x f ⟨f, hf, rfl⟩

/-- When `1 ∈ P`, `Nf ≥ 1` (`[Nonempty (Fin Nf)]`), and `s > 0`, the modal weights
`modalTraceAlpha` sum to `∑ k, s k > 0` and admit at least one strictly positive entry, ensuring
that `{i | 0 < α i}` and `Fin Nv` are nonempty. -/
theorem exists_pos_modalTraceAlpha {X : Type*} {Nv Np Nf : ℕ} [Nonempty (Fin Nf)]
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) (x : Fin Nf → X) :
    let α := modalTraceAlpha ϖ (fun j z ↦ (b j : X → ℝ) z) s x y
    ∑ i : Fin Nv, α i = ∑ k : Fin Nf, s k ∧
      0 < ∑ i : Fin Nv, α i ∧
      (Finset.univ.filter (fun i : Fin Nv ↦ 0 < α i)).Nonempty ∧
      (Finset.univ : Finset (Fin Nv)).Nonempty := by
  intro α
  have htr := sum_mul_eq_sum_modalTraceAlpha_of_orthonormal b hortho s x
  obtain ⟨hpos_sum, i₀, hi₀⟩ := exists_pos_of_trace_transfer h1 hs htr
  exact ⟨sum_trace_transfer_eq_sum h1 htr, hpos_sum,
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩, ⟨i₀, Finset.mem_univ i₀⟩⟩

/-- **Modal CFL Ratio Identity (Normalized Unit-Sum Weights)**: when `1 ∈ P`, `Nf ≥ 1`, `s > 0`,
`ϖ > 0` with `∑ i, ϖ i = 1`, and `b : Module.Basis (Fin Np) ℝ P` is `ϖ`-orthonormal (corresponding
to cell-average orthonormal modes `⟨φ_i, φ_j⟩_κ = δ_{ij}`), setting
`α = modalTraceAlpha ϖ φ s x y`, `ε = modalTraceEpsilon ϖ α`, `ν i = ϖ i - ε * α i`, and
`β k = ε * s k` yields a convex trace quadrature (`ν ≥ 0`, `β > 0`, `∑ ν + ∑ β = 1`) satisfying
`s k / β k = ε⁻¹ = max_i ∑_j ∑_l s_l φ_j(x_l) φ_j(y_i)` for every `k : Fin Nf`. -/
theorem modal_trace_s_div_beta_eq_sup' {X : Type*} {Nv Np Nf : ℕ} [Nonempty (Fin Nf)]
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) (hϖ_sum : ∑ i : Fin Nv, ϖ i = 1)
    {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) (x : Fin Nf → X)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon ϖ α
    let ν : Fin Nv → ℝ := fun i ↦ ϖ i - ε * α i
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    0 < ε ∧
      (∀ i : Fin Nv, 0 ≤ ν i) ∧
      (∀ k : Fin Nf, 0 < β k) ∧
      (∑ i : Fin Nv, ν i + ∑ k : Fin Nf, β k = 1) ∧
      (∀ f ∈ P, ∑ i : Fin Nv, ϖ i * f (y i) =
        ∑ i : Fin Nv, ν i * f (y i) + ∑ k : Fin Nf, β k * f (x k)) ∧
      (∀ k : Fin Nf, s k / β k = ε⁻¹) ∧
      ε⁻¹ = Finset.univ.sup' hNv
        (fun i ↦ ∑ j : Fin Np, ∑ l : Fin Nf, s l * φ j (x l) * φ j (y i)) := by
  intro φ α ε ν β
  have htr := sum_mul_eq_sum_modalTraceAlpha_of_orthonormal b hortho s x
  obtain ⟨_, _, hpos_filt, _⟩ := exists_pos_modalTraceAlpha h1 b hortho hs x
  have hε : 0 < ε := modalTraceEpsilon_pos hϖ α
  have hquad : ∀ f ∈ P, ∑ i : Fin Nv, ϖ i * f (y i) =
      ∑ i : Fin Nv, ν i * f (y i) + ∑ k : Fin Nf, β k * f (x k) := by
    intro f hf
    have htr_f := congrArg (ε * ·) (htr f hf)
    simp only [Finset.mul_sum, ← mul_assoc] at htr_f
    have hsplit : ∑ i : Fin Nv, ν i * f (y i) =
        (∑ i : Fin Nv, ϖ i * f (y i)) - ∑ i : Fin Nv, ε * α i * f (y i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
    rw [hsplit, ← htr_f, sub_add_cancel]
  have hsum1 : ∑ i : Fin Nv, ν i + ∑ k : Fin Nf, β k = 1 := by
    simpa [hϖ_sum] using (hquad 1 h1).symm
  refine ⟨hε, fun i ↦ sub_modalTraceEpsilon_mul_nonneg hϖ α i, fun k ↦ mul_pos hε (hs k),
    hsum1, hquad, fun k ↦ div_modalTraceEpsilon_mul_eq_inv ϖ α (hs k), ?_⟩
  rw [inv_modalTraceEpsilon_eq_sup'_univ hϖ hpos_filt hNv]
  refine Finset.sup'_congr hNv rfl fun i _ ↦ ?_
  rw [modalTraceAlpha_apply, mul_div_cancel_left₀ _ (hϖ i).ne']

/-- **Modal CFL Ratio Identity (Unnormalized Cell-Volume Form)**: when `∑ i, ϖ i = vol > 0` and
`b : Module.Basis (Fin Np) ℝ P` is orthonormal with respect to the unnormalized `ϖ`-inner product
`∑ r, ϖ r * b_i(y_r) * b_j(y_r) = δ_{ij}`, normalizing `ϖNorm i = ϖ i / vol` and setting
`α = modalTraceAlpha ϖ φ s x y`, `ε = modalTraceEpsilon ϖNorm α`, and `β k = ε * s k` gives
`s k / β k = ε⁻¹ = vol * max_i ∑_j ∑_l s_l φ_j(x_l) φ_j(y_i)`. -/
theorem modal_trace_s_div_beta_eq_vol_mul_sup' {X : Type*} {Nv Np Nf : ℕ} [Nonempty (Fin Nf)]
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i : Fin Nv, 0 < ϖ i) {vol : ℝ} (hvol : ∑ i : Fin Nv, ϖ i = vol)
    {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    {s : Fin Nf → ℝ} (hs : ∀ k : Fin Nf, 0 < s k) (x : Fin Nf → X)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon (fun i ↦ ϖ i / vol) α
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    0 < vol ∧ 0 < ε ∧
      (∀ k : Fin Nf, s k / β k = ε⁻¹) ∧
      ε⁻¹ = vol * Finset.univ.sup' hNv
        (fun i ↦ ∑ j : Fin Np, ∑ l : Fin Nf, s l * φ j (x l) * φ j (y i)) := by
  intro φ α ε β
  have hvol_pos : 0 < vol := hvol ▸ Finset.sum_pos (fun i _ ↦ hϖ i) hNv
  have hϖNorm : ∀ i : Fin Nv, 0 < ϖ i / vol := fun i ↦ div_pos (hϖ i) hvol_pos
  obtain ⟨_, _, hpos_filt, _⟩ := exists_pos_modalTraceAlpha h1 b hortho hs x
  have hε_eq : ε = modalTraceEpsilon ϖ α / vol := modalTraceEpsilon_div_const ϖ α hvol_pos hpos_filt
  refine ⟨hvol_pos, modalTraceEpsilon_pos hϖNorm α,
    fun k ↦ div_modalTraceEpsilon_mul_eq_inv (fun i ↦ ϖ i / vol) α (hs k), ?_⟩
  rw [hε_eq, inv_div, div_eq_mul_inv, inv_modalTraceEpsilon_eq_sup'_univ hϖ hpos_filt hNv]
  congr 1
  refine Finset.sup'_congr hNv rfl fun i _ ↦ ?_
  rw [modalTraceAlpha_apply, mul_div_cancel_left₀ _ (hϖ i).ne']

end ModalQuadrature

/-! ### Concrete degree-`1` Gauss–Legendre trace quadrature witness on `[-1, 1]` -/

section GaussLegendreWitness

/-- Both `1 / √3` and `-1 / √3` belong to the reference interval `Set.Icc (-1 : ℝ) 1`. -/
theorem inv_sqrt_three_mem_Icc :
    (1 / Real.sqrt 3 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      (-(1 / Real.sqrt 3) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsq3_ge_one : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  have hle1 : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ hsq3_ge_one (by positivity)
  exact ⟨⟨by linarith, hle1⟩, ⟨by linarith, by linarith⟩⟩

/-- Two-point Gauss–Legendre volume nodes `(-1/√3, 1/√3)` on the reference interval `[-1, 1]`. -/
noncomputable def gaussLegendreTwoNode : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
  ![⟨-(1 / Real.sqrt 3), inv_sqrt_three_mem_Icc.2⟩, ⟨1 / Real.sqrt 3, inv_sqrt_three_mem_Icc.1⟩]

theorem gaussLegendreTwoNode_def :
    gaussLegendreTwoNode =
      ![⟨-(1 / Real.sqrt 3), inv_sqrt_three_mem_Icc.2⟩,
        ⟨1 / Real.sqrt 3, inv_sqrt_three_mem_Icc.1⟩] := rfl

@[simp, grind =]
theorem gaussLegendreTwoNode_zero_coe :
    (gaussLegendreTwoNode 0 : ℝ) = -(1 / Real.sqrt 3) := rfl

@[simp, grind =]
theorem gaussLegendreTwoNode_one_coe :
    (gaussLegendreTwoNode 1 : ℝ) = 1 / Real.sqrt 3 := rfl

/-- Cell-average orthonormal affine Legendre modes `φ₀(z) = 1`, `φ₁(z) = √3 * z` on `[-1, 1]`. -/
noncomputable def affineLegendreMode : Fin 2 → C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ![1, ⟨fun z ↦ Real.sqrt 3 * (z : ℝ), continuous_const.mul continuous_subtype_val⟩]

theorem affineLegendreMode_def :
    affineLegendreMode =
      ![(1 : C(Set.Icc (-1 : ℝ) 1, ℝ)),
        ⟨fun z ↦ Real.sqrt 3 * (z : ℝ), continuous_const.mul continuous_subtype_val⟩] := rfl

@[simp, grind =]
theorem affineLegendreMode_zero_apply (z : Set.Icc (-1 : ℝ) 1) :
    affineLegendreMode 0 z = 1 := rfl

@[simp, grind =]
theorem affineLegendreMode_one_apply (z : Set.Icc (-1 : ℝ) 1) :
    affineLegendreMode 1 z = Real.sqrt 3 * (z : ℝ) := rfl

private lemma integral_Icc_neg_one_one_eq (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (g : ℝ → ℝ)
    (hfg : ∀ z : Set.Icc (-1 : ℝ) 1, f z = g z) :
    ∫ z : Set.Icc (-1 : ℝ) 1, f z
      ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
        ∫ t in (-1 : ℝ)..1, g t := by
  have h1 : ∫ z : Set.Icc (-1 : ℝ) 1, f z
      ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
        ∫ t in Set.Icc (-1 : ℝ) 1, g t := by
    simpa [hfg] using
      integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Icc (-1 : ℝ) 1)
        measurableSet_Icc g
  rw [h1, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

private lemma measureReal_univ_Icc_neg_one_one :
    (Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume).real Set.univ = 2 := by
  rw [Measure.real,
    (MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1))).comap_apply,
    Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

/-- `[Nontrivial]` witness on the reference interval `Set.Icc (-1 : ℝ) 1`. -/
theorem nontrivial_Icc_neg_one_one : Nontrivial (Set.Icc (-1 : ℝ) 1) :=
  ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num at hv⟩

/-- The `2`-point Gauss–Legendre rule `(±1/√3, weights = 1)` integrates all products `f * g` of
affine polynomials `f, g ∈ span ℝ {1, z}` on `[-1, 1]` exactly against Lebesgue measure. -/
theorem exact_mul_gaussLegendreTwo_affine :
    let coord : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    let P : Submodule ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) := Submodule.span ℝ {1, coord}
    ∀ f ∈ P, ∀ g ∈ P,
      ∫ z : Set.Icc (-1 : ℝ) 1, f z * g z
        ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
          ∑ i : Fin 2, (1 : ℝ) * f (gaussLegendreTwoNode i) * g (gaussLegendreTwoNode i) := by
  intro coord P f hf g hg
  have hmem_form : ∀ h ∈ P, ∃ a b : ℝ, ∀ z : Set.Icc (-1 : ℝ) 1, h z = a + b * (z : ℝ) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · exact ⟨1, 0, fun _ ↦ by simp⟩
      · exact ⟨0, 1, fun _ ↦ by simp [coord]⟩
    | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, b₁, h₁⟩ := ih₁
      obtain ⟨a₂, b₂, h₂⟩ := ih₂
      exact ⟨a₁ + a₂, b₁ + b₂, fun z ↦ by simp only [ContinuousMap.add_apply, h₁ z, h₂ z]; ring⟩
    | smul c u _ ih =>
      obtain ⟨a, b, h₀⟩ := ih
      exact ⟨c * a, c * b, fun z ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, h₀ z]; ring⟩
  obtain ⟨a₁, b₁, hf_eq⟩ := hmem_form f hf
  obtain ⟨a₂, b₂, hg_eq⟩ := hmem_form g hg
  have hprod_int : ∫ z : Set.Icc (-1 : ℝ) 1, f z * g z
      ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
        2 * a₁ * a₂ + (2 / 3 : ℝ) * b₁ * b₂ := by
    change ∫ z : Set.Icc (-1 : ℝ) 1, (f * g) z
      ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) = _
    rw [integral_Icc_neg_one_one_eq (f * g)
      (fun t ↦ a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * t + (b₁ * b₂) * t ^ 2)
      (fun z ↦ by simp only [ContinuousMap.mul_apply, hf_eq z, hg_eq z]; ring)]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ a₁ * a₂) volume (-1) 1 :=
      continuous_const.intervalIntegrable (-1) 1
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ (a₁ * b₂ + b₁ * a₂) * t) volume (-1) 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (b₁ * b₂) * t ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_add (hc1.add hc2) hi2,
      intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [hprod_int, Fin.sum_univ_two, hf_eq, hg_eq, hf_eq, hg_eq, gaussLegendreTwoNode_zero_coe,
    gaussLegendreTwoNode_one_coe]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne3]
  linear_combination 2 * b₁ * b₂ * hsq3

/-- Cell-average and discrete `(1/2)`-weighted orthonormality of `affineLegendreMode` on
`[-1, 1]`. -/
theorem orthonormal_affineLegendreMode (i j : Fin 2) :
    (∑ r : Fin 2, (1 / 2 : ℝ) * affineLegendreMode i (gaussLegendreTwoNode r) *
        affineLegendreMode j (gaussLegendreTwoNode r) = if i = j then 1 else 0) ∧
      ⨍ z : Set.Icc (-1 : ℝ) 1, affineLegendreMode i z * affineLegendreMode j z
        ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
          if i = j then 1 else 0 := by
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdisc : ∑ r : Fin 2, (1 / 2 : ℝ) * affineLegendreMode i (gaussLegendreTwoNode r) *
      affineLegendreMode j (gaussLegendreTwoNode r) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, hne3]
    norm_num
  refine ⟨hdisc, ?_⟩
  let coord : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let P : Submodule ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) := Submodule.span ℝ {1, coord}
  have hmem : ∀ m : Fin 2, affineLegendreMode m ∈ P := by
    intro m
    fin_cases m
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · change Real.sqrt 3 • coord ∈ P
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [average_eq, measureReal_univ_Icc_neg_one_one, smul_eq_mul,
    exact_mul_gaussLegendreTwo_affine (affineLegendreMode i) (hmem i) (affineLegendreMode j)
      (hmem j),
    ← hdisc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Concrete Symmetric Degree-`1` Modal Trace Witness on `[-1, 1]`**: for the `2`-point
Gauss–Legendre volume nodes `±1/√3` with normalized weights `(1/2, 1/2)`, orthonormal Legendre
modes `(1, √3 z)`, and symmetric endpoint weights `s = (1/2, 1/2)` at `(-1, 1)`, one obtains
`α = (1/2, 1/2)`, `modalTraceEpsilon = 1`, `ν = (0, 0) ≥ 0`, `β = (1/2, 1/2) > 0`, and exact
cell-average integration on all affine polynomials `f ∈ span ℝ {1, z}`. -/
theorem gaussLegendreTwo_symmetric_trace_witness :
    let x : Fin 2 → Set.Icc (-1 : ℝ) 1 := ![⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
    let ϖ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let φ : Fin 2 → Set.Icc (-1 : ℝ) 1 → ℝ := fun j z ↦ affineLegendreMode j z
    let α := modalTraceAlpha ϖ φ s x gaussLegendreTwoNode
    let ε := modalTraceEpsilon ϖ α
    let ν : Fin 2 → ℝ := fun i ↦ ϖ i - ε * α i
    let β : Fin 2 → ℝ := fun k ↦ ε * s k
    let P : Submodule ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      Submodule.span ℝ {1, ⟨Subtype.val, continuous_subtype_val⟩}
    α = ![1 / 2, 1 / 2] ∧ ε = 1 ∧
      (∀ i : Fin 2, 0 ≤ ν i) ∧ (∀ k : Fin 2, 0 < β k) ∧
      (∑ i : Fin 2, ν i + ∑ k : Fin 2, β k = 1) ∧
      ∀ f ∈ P,
        ⨍ z : Set.Icc (-1 : ℝ) 1, f z
          ∂(Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) =
            ∑ i : Fin 2, ν i * f (gaussLegendreTwoNode i) + ∑ k : Fin 2, β k * f (x k) := by
  intro x ϖ s φ α ε ν β P
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hα : α = ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> simp [α, φ, ϖ, s, x, modalTraceAlpha_apply, Fin.sum_univ_two, hne3] <;> ring
  have hε : ε = 1 := by
    have hne_filt : (Finset.univ.filter (fun i : Fin 2 ↦ 0 < α i)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hα]; norm_num⟩⟩
    change modalTraceEpsilon ϖ α = 1
    rw [modalTraceEpsilon_eq_inf' ϖ α hne_filt]
    apply le_antisymm
    · have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 < α i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hα]; norm_num⟩
      exact (Finset.inf'_le (fun i ↦ ϖ i / α i) h0).trans (by rw [hα]; simp [ϖ])
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> simp [hα, ϖ]
  have hν0 : ∀ i : Fin 2, ν i = 0 := fun i ↦ by fin_cases i <;> simp [ν, hε, hα, ϖ]
  have hβ_eq : ∀ k : Fin 2, β k = 1 / 2 := fun k ↦ by fin_cases k <;> simp [β, hε, s]
  refine ⟨hα, hε, fun i ↦ by rw [hν0 i], fun k ↦ by rw [hβ_eq k]; norm_num,
    by simp [hν0, hβ_eq], ?_⟩
  intro f hf
  have h1P : (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) ∈ P := Submodule.subset_span (Set.mem_insert _ _)
  have hf1 := exact_mul_gaussLegendreTwo_affine f hf 1 h1P
  simp only [ContinuousMap.one_apply, mul_one] at hf1
  rw [average_eq, measureReal_univ_Icc_neg_one_one, smul_eq_mul, hf1]
  clear hf1
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · simp [hν0, hβ_eq]
    · simp [Fin.sum_univ_two, hν0, hβ_eq, x]
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib] at ih₁ ih₂ ⊢
    linarith
  | smul c g _ ih =>
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at ih ⊢
    calc
      2⁻¹ * ∑ i : Fin 2, 1 * (c * g (gaussLegendreTwoNode i))
          = c * (2⁻¹ * ∑ i : Fin 2, 1 * g (gaussLegendreTwoNode i)) := by
            simp [Fin.sum_univ_two]; ring
      _ = c * (∑ i : Fin 2, ν i * g (gaussLegendreTwoNode i) + ∑ k : Fin 2, β k * g (x k)) := by
            rw [ih]
      _ = ∑ i : Fin 2, ν i * (c * g (gaussLegendreTwoNode i)) +
            ∑ k : Fin 2, β k * (c * g (x k)) := by
            simp [Fin.sum_univ_two]; ring

/-- **Concrete Asymmetric Degree-`1` Modal Trace Witness on `[-1, 1]`**: for asymmetric positive
endpoint weights `s = (1/4, 3/4)` at `(-1, 1)` on the same `2`-point Gauss–Legendre affine space,
the interior volume weight `ν 0` is strictly positive alongside strictly positive trace weights
`β 0, β 1 > 0`, with `ε = 2 / (2 + √3)`. -/
theorem gaussLegendreTwo_asymmetric_trace_witness :
    let x : Fin 2 → Set.Icc (-1 : ℝ) 1 := ![⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
    let ϖ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let s : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let φ : Fin 2 → Set.Icc (-1 : ℝ) 1 → ℝ := fun j z ↦ affineLegendreMode j z
    let α := modalTraceAlpha ϖ φ s x gaussLegendreTwoNode
    let ε := modalTraceEpsilon ϖ α
    let ν : Fin 2 → ℝ := fun i ↦ ϖ i - ε * α i
    let β : Fin 2 → ℝ := fun k ↦ ε * s k
    ε = 2 / (2 + Real.sqrt 3) ∧
      0 < ν 0 ∧ ν 1 = 0 ∧ 0 < β 0 ∧ 0 < β 1 ∧
      ∑ i : Fin 2, ν i + ∑ k : Fin 2, β k = 1 := by
  intro x ϖ s φ α ε ν β
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt_two : Real.sqrt 3 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  have hden_pos : (0 : ℝ) < 2 + Real.sqrt 3 := by linarith
  have hden_ne : (2 + Real.sqrt 3 : ℝ) ≠ 0 := hden_pos.ne'
  have hα0 : α 0 = (2 - Real.sqrt 3) / 4 := by
    simp [α, φ, ϖ, s, x, modalTraceAlpha_apply, Fin.sum_univ_two, hne3]
    ring
  have hα1 : α 1 = (2 + Real.sqrt 3) / 4 := by
    simp [α, φ, ϖ, s, x, modalTraceAlpha_apply, Fin.sum_univ_two, hne3]
    ring
  have hα1_pos : 0 < α 1 := by rw [hα1]; linarith
  have hε : ε = 2 / (2 + Real.sqrt 3) := by
    have hne_filt : (Finset.univ.filter (fun i : Fin 2 ↦ 0 < α i)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hα1_pos⟩⟩
    change modalTraceEpsilon ϖ α = 2 / (2 + Real.sqrt 3)
    rw [modalTraceEpsilon_eq_inf' ϖ α hne_filt]
    have hr1 : ϖ 1 / α 1 = 2 / (2 + Real.sqrt 3) := by
      simp only [ϖ, Matrix.cons_val_one, Matrix.cons_val_zero, hα1]
      field_simp [hden_ne]
      ring
    have hr0 : 2 / (2 + Real.sqrt 3) ≤ ϖ 0 / α 0 := by
      simp only [ϖ, Matrix.cons_val_zero, hα0]
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      nlinarith
    apply le_antisymm
    · exact (Finset.inf'_le (fun i ↦ ϖ i / α i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hα1_pos⟩)).trans hr1.le
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i
      · exact hr0
      · exact hr1.ge
  have hε_pos : 0 < ε := by rw [hε]; positivity
  have hν0 : 0 < ν 0 := by
    simp only [ν, ϖ, Matrix.cons_val_zero, hε, hα0]
    rw [sub_pos, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    nlinarith
  have hν1 : ν 1 = 0 := by
    simp only [ν, ϖ, Matrix.cons_val_one, Matrix.cons_val_zero, hε, hα1]
    field_simp [hden_ne]
    ring
  refine ⟨hε, hν0, hν1, mul_pos hε_pos (by simp [s]), mul_pos hε_pos (by simp [s]), ?_⟩
  simp only [Fin.sum_univ_two, ν, β, ϖ, s, Matrix.cons_val_zero, Matrix.cons_val_one, hε, hα0,
    hα1]
  field_simp [hden_ne]
  ring

end GaussLegendreWitness

end NumericalAnalysis

end Papers.arxiv_2203_05452
