module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_13910.FiniteDifferenceScheme

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Boundary Interpolation and Quadrature Convergence

Formalization of the piecewise-constant boundary interpolation operator `S_Π`, boundary cell
geometry, closed-form product integrals, basis-indicator evaluations, and rectangular quadrature
convergence from Section 4.2 of Wodecki et al. (`PF-Adjoint1.tex`, `arXiv:2208.13910v1`) under
standard Lean axioms:

- Clipped boundary-interpolation cell intervals `boundaryCellInterval` (`M_{k,i,0}`) and effective
  cell widths `cellWidth` (`Δ / 2` at endpoints `0` and `N - 1`, `Δ` at interior nodes), with
  exact Lebesgue measure, partition-of-length identity `sum_cellWidth`, and pairwise disjointness.
- Piecewise-constant edge interpolation `edgeStepInterp` (`S_Π`), pointwise product compatibility,
  and exact closed-form integrals `integral_edgeStepInterp` and `integral_edgeStepInterp_mul`.
- Unit basis mesh indicators `basisMesh` (`e_{k₀,i₀}`): exact interior identity
  `integral_edgeStepInterp_basisMesh_interior`, halved time-boundary evaluation
  `integral_edgeStepInterp_basisMesh_timeBoundary_ne` (with concrete specialization
  `edgeStepInterp_timeBoundary_counterexample`), and quartered corner evaluation
  `integral_edgeStepInterp_basisMesh_corner_ne`.
- Quantitative `O(Δt + Δx₁ + Δx₂)` quadrature bound
  `abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le` and mesh-refinement convergence
  `tendsto_boundaryInterpInnerProd_sub_approxBoundaryQuad` for the corner-omitting boundary
  quadrature rule `approxBoundaryQuad`.

## Main declarations

* `Papers.arxiv_2208_13910.boundaryCellInterval`, `Papers.arxiv_2208_13910.cellWidth`:
  clipped boundary-interpolation cell intervals and effective cell lengths.
* `Papers.arxiv_2208_13910.volume_boundaryCellInterval`,
  `Papers.arxiv_2208_13910.volumeReal_boundaryCellInterval`,
  `Papers.arxiv_2208_13910.sum_cellWidth`,
  `Papers.arxiv_2208_13910.disjoint_boundaryCellInterval`: cell measure, total length, and
  pairwise disjointness.
* `Papers.arxiv_2208_13910.edgeStepInterp`,
  `Papers.arxiv_2208_13910.edgeStepInterp_eq_of_mem`,
  `Papers.arxiv_2208_13910.edgeStepInterp_mul`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_mul`: piecewise-constant boundary
  interpolation `S_Π` and closed-form `L²` inner products.
* `Papers.arxiv_2208_13910.basisMesh`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_interior`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_timeBoundary_ne`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_corner_ne`,
  `Papers.arxiv_2208_13910.edgeStepInterp_timeBoundary_counterexample`: basis-indicator
  integrals at interior, time-boundary, and corner mesh indices.
* `Papers.arxiv_2208_13910.boundaryInterpInnerProd`,
  `Papers.arxiv_2208_13910.approxBoundaryQuad`,
  `Papers.arxiv_2208_13910.abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le`,
  `Papers.arxiv_2208_13910.tendsto_boundaryInterpInnerProd_sub_approxBoundaryQuad`: exact
  four-edge `S_Π` inner product, corner-omitting uniform quadrature, quantitative error bound,
  and asymptotic convergence.

## Source correspondence

* , :
  `Papers.arxiv_2208_13910.boundaryCellInterval`,
  `Papers.arxiv_2208_13910.cellWidth`,
  `Papers.arxiv_2208_13910.edgeStepInterp`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_mul`,
  `Papers.arxiv_2208_13910.boundaryInterpInnerProd`,
  `Papers.arxiv_2208_13910.approxBoundaryQuad`,
  `Papers.arxiv_2208_13910.abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le`,
  `Papers.arxiv_2208_13910.tendsto_boundaryInterpInnerProd_sub_approxBoundaryQuad`.
* :
  `Papers.arxiv_2208_13910.basisMesh`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_interior`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_timeBoundary_ne`,
  `Papers.arxiv_2208_13910.integral_edgeStepInterp_basisMesh_corner_ne`,
  `Papers.arxiv_2208_13910.edgeStepInterp_timeBoundary_counterexample`.

## Formalization Notes

In `arXiv:2208.13910v1` (Section 4.2, Eq. ), the integral of
`(S_Π p_{3,h})(S_Π e_{k,i,j})` over `(0, T) × ∂Ω` is written with un-halved weight
`Δt Δx₁` (for `j ∈ {1, N_{x₂} - 1}`) or `Δt Δx₂` (for `i ∈ {1, N_{x₁} - 1}`) without restricting
`k` to interior time levels. Under the clipped cell definition `M_{k,i,0}`, interior time levels
`1 ≤ k ≤ N_t - 2` satisfy this formula (`integral_edgeStepInterp_basisMesh_interior`), whereas the
cutoff time levels `k ∈ {0, N_t - 1}` carry an additional factor `1 / 2`
(`integral_edgeStepInterp_basisMesh_timeBoundary_ne`, concrete specialization
`edgeStepInterp_timeBoundary_counterexample`) and spatial-temporal corner cells carry `1 / 4`
(`integral_edgeStepInterp_basisMesh_corner_ne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_13910

open Filter MeasureTheory Set
open scoped Topology

section BoundaryQuadrature

/-- Open boundary-interpolation cell interval `((i - 1/2) Δ, (i + 1/2) Δ) ∩ (0, L)` matching
`M_{k,i,0}` on `[0, L]` with `N` mesh points. -/
def boundaryCellInterval (L : ℝ) (N i : ℕ) : Set ℝ :=
  Set.Ioo (max 0 (((i : ℝ) - 1 / 2) * (L / ((N : ℝ) - 1))))
    (min L (((i : ℝ) + 1 / 2) * (L / ((N : ℝ) - 1))))

/-- Function-level definition of `boundaryCellInterval`. -/
lemma boundaryCellInterval_def (L : ℝ) (N : ℕ) : boundaryCellInterval L N = fun i : ℕ ↦
    Set.Ioo (max 0 (((i : ℝ) - 1 / 2) * (L / ((N : ℝ) - 1))))
      (min L (((i : ℝ) + 1 / 2) * (L / ((N : ℝ) - 1)))) := by rfl

/-- Pointwise evaluation of `boundaryCellInterval`. -/
lemma boundaryCellInterval_apply (L : ℝ) (N i : ℕ) : boundaryCellInterval L N i =
    Set.Ioo (max 0 (((i : ℝ) - 1 / 2) * (L / ((N : ℝ) - 1))))
      (min L (((i : ℝ) + 1 / 2) * (L / ((N : ℝ) - 1)))) := by rfl

/-- Membership characterization for `boundaryCellInterval`. -/
@[simp, grind =] lemma mem_boundaryCellInterval_iff {L : ℝ} {N i : ℕ} {x : ℝ} :
    x ∈ boundaryCellInterval L N i ↔
      max 0 (((i : ℝ) - 1 / 2) * (L / ((N : ℝ) - 1))) < x ∧
        x < min L (((i : ℝ) + 1 / 2) * (L / ((N : ℝ) - 1))) := by rfl

/-- Every `boundaryCellInterval L N i` is a subset of `Set.Ioo 0 L`. -/
lemma boundaryCellInterval_subset_Ioo (L : ℝ) (N i : ℕ) :
    boundaryCellInterval L N i ⊆ Set.Ioo 0 L := fun _ hx ↦
  ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩

/-- Measurability of `boundaryCellInterval`. -/
lemma measurableSet_boundaryCellInterval (L : ℝ) (N i : ℕ) :
    MeasurableSet (boundaryCellInterval L N i) := measurableSet_Ioo

/-- Effective cell length: `Δ / 2` at `i ∈ {0, N - 1}` and `Δ` for interior `1 ≤ i ≤ N - 2`. -/
def cellWidth (L : ℝ) (N i : ℕ) : ℝ :=
  if i = 0 ∨ i = N - 1 then (L / ((N : ℝ) - 1)) / 2 else L / ((N : ℝ) - 1)

/-- Function-level definition of `cellWidth`. -/
lemma cellWidth_def (L : ℝ) (N : ℕ) : cellWidth L N = fun i ↦
    if i = 0 ∨ i = N - 1 then (L / ((N : ℝ) - 1)) / 2 else L / ((N : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `cellWidth`. -/
@[simp, grind =] lemma cellWidth_apply (L : ℝ) (N i : ℕ) : cellWidth L N i =
    if i = 0 ∨ i = N - 1 then (L / ((N : ℝ) - 1)) / 2 else L / ((N : ℝ) - 1) := by rfl

/-- Nonnegativity of `cellWidth L N i` for `0 ≤ L` and `2 ≤ N`. -/
lemma cellWidth_nonneg {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 2 ≤ N) (i : ℕ) :
    0 ≤ cellWidth L N i := by
  rw [cellWidth_apply]
  have hden : (0 : ℝ) ≤ L / ((N : ℝ) - 1) :=
    div_nonneg hL (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N)))
  split_ifs <;> linarith

private lemma boundaryCellInterval_endpoints {L : ℝ} {N i : ℕ}
    (hL : 0 < L) (hN : 2 ≤ N) (hi : i < N) :
    min L (((i : ℝ) + 1 / 2) * (L / ((N : ℝ) - 1))) -
        max 0 (((i : ℝ) - 1 / 2) * (L / ((N : ℝ) - 1))) = cellWidth L N i := by
  set Δ := L / ((N : ℝ) - 1)
  have hΔ : 0 < Δ := by simpa only [gridSpaceStep_apply] using gridSpaceStep_pos hL hN
  have hNΔ : ((N : ℝ) - 1) * Δ = L := by
    simpa only [gridSpaceStep_apply] using mul_gridSpaceStep_pred (L := L) hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [cellWidth_apply]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [max_eq_left (by simp; nlinarith), min_eq_right (by simp; nlinarith),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
    simp only [Nat.cast_zero]; change (0 + 1 / 2) * Δ - 0 = Δ / 2; ring
  · rcases eq_or_ne i (N - 1) with rfl | hiN
    · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [max_eq_right (by rw [hcast]; nlinarith), min_eq_left (by rw [hcast]; nlinarith),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), hcast]
      change L - ((N : ℝ) - 1 - 1 / 2) * Δ = Δ / 2; linarith
    · have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi0)
      have hi2 : (i : ℝ) + 2 ≤ N := by exact_mod_cast (show i + 2 ≤ N by omega)
      rw [max_eq_right (mul_nonneg (by linarith) hΔ.le), min_eq_right (by nlinarith),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hi0, hiN⟩))]
      change ((i : ℝ) + 1 / 2) * Δ - ((i : ℝ) - 1 / 2) * Δ = Δ; ring

/-- Exact Lebesgue measure of `boundaryCellInterval L N i` for `0 < L`, `2 ≤ N`, `i < N`. -/
theorem volume_boundaryCellInterval {L : ℝ} {N i : ℕ} (hL : 0 < L) (hN : 2 ≤ N) (hi : i < N) :
    volume (boundaryCellInterval L N i) = ENNReal.ofReal (cellWidth L N i) := by
  rw [boundaryCellInterval_apply, Real.volume_Ioo, boundaryCellInterval_endpoints hL hN hi]

/-- Real-valued Lebesgue measure of `boundaryCellInterval L N i`. -/
theorem volumeReal_boundaryCellInterval {L : ℝ} {N i : ℕ} (hL : 0 < L) (hN : 2 ≤ N) (hi : i < N) :
    volume.real (boundaryCellInterval L N i) = cellWidth L N i := by
  rw [Measure.real_def, volume_boundaryCellInterval hL hN hi,
    ENNReal.toReal_ofReal (cellWidth_nonneg hL.le hN i)]

/-- Sum of all boundary cell widths on `[0, L]` equals `L`. -/
theorem sum_cellWidth {L : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range N, cellWidth L N i = L := by
  have hsplit : Finset.range N = insert 0 (insert (N - 1) (Finset.Ico 1 (N - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hconst : ∀ i ∈ Finset.Ico 1 (N - 1), cellWidth L N i = L / ((N : ℝ) - 1) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; rw [cellWidth_apply, ite_eq_right_iff.mpr (by omega)]
  have hint : ∑ i ∈ Finset.Ico 1 (N - 1), cellWidth L N i =
      (((N - 2 : ℕ) : ℝ)) * (L / ((N : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
      show N - 1 - 1 = N - 2 by omega, nsmul_eq_mul]
  rw [hint, Nat.cast_sub hN, Nat.cast_ofNat]
  simp only [cellWidth_apply, true_or, or_true, ite_true]
  have hden : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  field_simp [hden]; ring

/-- Open boundary cells for distinct indices `i ≠ j` are pairwise disjoint. -/
theorem disjoint_boundaryCellInterval {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (boundaryCellInterval L N i) (boundaryCellInterval L N j) := by
  wlog hlt : i < j with hsymm
  · exact (hsymm hL hN hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  rw [Set.disjoint_left]; intro x hxi hxj; rw [mem_boundaryCellInterval_iff] at hxi hxj
  have hΔ : 0 < L / ((N : ℝ) - 1) := by
    simpa only [gridSpaceStep_apply] using gridSpaceStep_pos hL hN
  have hstep : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
  nlinarith [lt_of_lt_of_le hxi.2 (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hxj.1]

/-- Piecewise-constant boundary-edge interpolation `S_Π` on `(0, T) × (0, L)`. -/
def edgeStepInterp (T L : ℝ) (N_t N_x : ℕ) (f : ℕ → ℕ → ℝ) (t x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
    (boundaryCellInterval T N_t k ×ˢ boundaryCellInterval L N_x i).indicator (fun _ ↦ f k i) (t, x)

/-- Function-level definition of `edgeStepInterp`. -/
lemma edgeStepInterp_def (T L : ℝ) (N_t N_x : ℕ) (f : ℕ → ℕ → ℝ) :
    edgeStepInterp T L N_t N_x f = fun t x ↦ ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
      (boundaryCellInterval T N_t k ×ˢ boundaryCellInterval L N_x i).indicator
        (fun _ ↦ f k i) (t, x) := by rfl

/-- Pointwise evaluation of `edgeStepInterp`. -/
@[simp, grind =] lemma edgeStepInterp_apply (T L : ℝ) (N_t N_x : ℕ) (f : ℕ → ℕ → ℝ) (t x : ℝ) :
    edgeStepInterp T L N_t N_x f t x = ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
      (boundaryCellInterval T N_t k ×ˢ boundaryCellInterval L N_x i).indicator
        (fun _ ↦ f k i) (t, x) := by rfl

/-- Evaluation of `edgeStepInterp` on a single cell `M_{k₀, i₀}` (`S_Π f = f k₀ i₀`). -/
theorem edgeStepInterp_eq_of_mem {T L : ℝ} {N_t N_x k₀ i₀ : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    (hk₀ : k₀ < N_t) (hi₀ : i₀ < N_x) (f : ℕ → ℕ → ℝ) {t x : ℝ}
    (ht : t ∈ boundaryCellInterval T N_t k₀) (hx : x ∈ boundaryCellInterval L N_x i₀) :
    edgeStepInterp T L N_t N_x f t x = f k₀ i₀ := by
  rw [edgeStepInterp_apply, Finset.sum_eq_single k₀, Finset.sum_eq_single i₀]
  · simp [Set.mem_prod, ht, hx]
  · intro i _ hi; rw [Set.indicator_of_notMem]; intro hmem
    exact (Set.disjoint_left.mp (disjoint_boundaryCellInterval hL hNx hi) hmem.2 hx).elim
  · intro h; exact (h (Finset.mem_range.mpr hi₀)).elim
  · intro k _ hk; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Set.indicator_of_notMem]; intro hmem
    exact (Set.disjoint_left.mp (disjoint_boundaryCellInterval hT hNt hk) hmem.1 ht).elim
  · intro h; exact (h (Finset.mem_range.mpr hk₀)).elim

/-- Pointwise multiplication of two `S_Π` interpolants equals the `S_Π` interpolant of their
pointwise product. -/
theorem edgeStepInterp_mul {T L : ℝ} {N_t N_x : ℕ} (hT : 0 < T) (hL : 0 < L)
    (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x) (f s : ℕ → ℕ → ℝ) (t x : ℝ) :
    edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x s t x =
      edgeStepInterp T L N_t N_x (fun k i ↦ f k i * s k i) t x := by
  by_cases hmem : ∃ k₀ ∈ Finset.range N_t, ∃ i₀ ∈ Finset.range N_x,
      t ∈ boundaryCellInterval T N_t k₀ ∧ x ∈ boundaryCellInterval L N_x i₀
  · obtain ⟨k₀, hk₀, i₀, hi₀, ht, hx⟩ := hmem; rw [Finset.mem_range] at hk₀ hi₀
    rw [edgeStepInterp_eq_of_mem hT hL hNt hNx hk₀ hi₀ f ht hx,
      edgeStepInterp_eq_of_mem hT hL hNt hNx hk₀ hi₀ s ht hx,
      edgeStepInterp_eq_of_mem hT hL hNt hNx hk₀ hi₀ _ ht hx]
  · have hzero : ∀ g : ℕ → ℕ → ℝ, edgeStepInterp T L N_t N_x g t x = 0 := fun g ↦ by
      rw [edgeStepInterp_apply]
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Set.indicator_of_notMem]; intro hpt; exact hmem ⟨k, hk, i, hi, hpt.1, hpt.2⟩
    rw [hzero f, hzero s, hzero _, mul_zero]

private lemma intervalIntegrable_indicator_cell (L : ℝ) (N i : ℕ) (c : ℝ) :
    IntervalIntegrable (fun x ↦ (boundaryCellInterval L N i).indicator (fun _ ↦ c) x) volume 0 L :=
  ((integrableOn_const (C := c) ((measure_mono (boundaryCellInterval_subset_Ioo L N i)).trans_lt
    (by simp [Real.volume_Ioo])).ne).integrable_indicator
    (measurableSet_boundaryCellInterval L N i)).intervalIntegrable

private lemma integral_indicator_cell {L : ℝ} (hL : 0 < L) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N)
    (c : ℝ) : (∫ x in (0 : ℝ)..L, (boundaryCellInterval L N i).indicator (fun _ ↦ c) x) =
      c * cellWidth L N i := by
  rw [intervalIntegral.integral_of_le hL.le,
    MeasureTheory.setIntegral_indicator (measurableSet_boundaryCellInterval L N i),
    Set.inter_eq_right.mpr ((boundaryCellInterval_subset_Ioo L N i).trans Set.Ioo_subset_Ioc_self),
    MeasureTheory.setIntegral_const, smul_eq_mul,
    volumeReal_boundaryCellInterval hL hN hi, mul_comm]

/-- Exact closed-form integral of `edgeStepInterp` over `(0, T) × (0, L)`. -/
theorem integral_edgeStepInterp {T L : ℝ} {N_t N_x : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x) (f : ℕ → ℕ → ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, edgeStepInterp T L N_t N_x f t x) =
      ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        f k i * (cellWidth T N_t k * cellWidth L N_x i) := by
  have hinner_eq : ∀ t : ℝ, (∫ x in (0 : ℝ)..L, edgeStepInterp T L N_t N_x f t x) =
      ∑ k ∈ Finset.range N_t, (boundaryCellInterval T N_t k).indicator
        (fun _ ↦ ∑ i ∈ Finset.range N_x, f k i * cellWidth L N_x i) t := fun t ↦ by
    have heq_f : (fun x ↦ edgeStepInterp T L N_t N_x f t x) =
        fun x ↦ ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
          (boundaryCellInterval T N_t k).indicator
            (fun _ ↦ (boundaryCellInterval L N_x i).indicator (fun _ ↦ f k i) x) t := by
      ext x; simp only [edgeStepInterp_apply]; refine Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases ht : t ∈ boundaryCellInterval T N_t k <;>
        by_cases hx : x ∈ boundaryCellInterval L N_x i <;> simp [Set.mem_prod, ht, hx]
    rw [heq_f, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ht : t ∈ boundaryCellInterval T N_t k
      · simp only [ht, Set.indicator_of_mem]
        rw [intervalIntegral.integral_finsetSum fun i _ ↦
          intervalIntegrable_indicator_cell L N_x i (f k i)]
        exact Finset.sum_congr rfl fun i hi ↦
          integral_indicator_cell hL hNx (Finset.mem_range.mp hi) (f k i)
      · simp [ht]
    · intro k _; by_cases ht : t ∈ boundaryCellInterval T N_t k
      · simp only [ht, Set.indicator_of_mem]
        refine Finset.induction_on (Finset.range N_x) (by simp [intervalIntegrable_const])
          fun i s his ih ↦ ?_
        simp_rw [Finset.sum_insert his]
        exact (intervalIntegrable_indicator_cell L N_x i (f k i)).add ih
      · simp only [ht, Set.indicator_of_notMem, not_false_eq_true]; exact intervalIntegrable_const
  simp_rw [hinner_eq]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ intervalIntegrable_indicator_cell T N_t k _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_indicator_cell hT hNt (Finset.mem_range.mp hk) _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact closed-form product integral of two `S_Π`-interpolated mesh functions. -/
theorem integral_edgeStepInterp_mul {T L : ℝ} {N_t N_x : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x) (f s : ℕ → ℕ → ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x s t x) =
      ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        f k i * s k i * (cellWidth T N_t k * cellWidth L N_x i) := by
  simp_rw [edgeStepInterp_mul hT hL hNt hNx]; exact integral_edgeStepInterp hT hL hNt hNx _

/-- Unit basis mesh indicator `e_{k₀, i₀}` (`1` at `(k₀, i₀)` and `0` elsewhere). -/
def basisMesh (k₀ i₀ k i : ℕ) : ℝ := if k = k₀ ∧ i = i₀ then 1 else 0

/-- Function-level definition of `basisMesh`. -/
lemma basisMesh_def (k₀ i₀ : ℕ) :
    basisMesh k₀ i₀ = fun k i ↦ if k = k₀ ∧ i = i₀ then 1 else 0 := by rfl

/-- Pointwise evaluation of `basisMesh`. -/
@[simp, grind =] lemma basisMesh_apply (k₀ i₀ k i : ℕ) :
    basisMesh k₀ i₀ k i = if k = k₀ ∧ i = i₀ then 1 else 0 := by rfl

/-- Exact evaluation of `S_Π f` tested against `S_Π (basisMesh k₀ i₀)`. -/
theorem integral_edgeStepInterp_basisMesh {T L : ℝ} {N_t N_x k₀ i₀ : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    (hk₀ : k₀ < N_t) (hi₀ : i₀ < N_x) (f : ℕ → ℕ → ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      f k₀ i₀ * (cellWidth T N_t k₀ * cellWidth L N_x i₀) := by
  rw [integral_edgeStepInterp_mul hT hL hNt hNx f (basisMesh k₀ i₀),
    Finset.sum_eq_single k₀, Finset.sum_eq_single i₀]
  · simp [basisMesh_apply]
  · intro i _ hi; simp [basisMesh_apply, hi]
  · intro h; exact (h (Finset.mem_range.mpr hi₀)).elim
  · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [basisMesh_apply, hk]
  · intro h; exact (h (Finset.mem_range.mpr hk₀)).elim

/-- Exact interior basis evaluation: for `1 ≤ k₀ ≤ N_t - 2` and `1 ≤ i₀ ≤ N_x - 2`, testing
`S_Π f` against `S_Π e_{k₀, i₀}` recovers `f k₀ i₀ * Δt * Δx`. -/
theorem integral_edgeStepInterp_basisMesh_interior {T L : ℝ} {N_t N_x k₀ i₀ : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    (hk₁ : 1 ≤ k₀) (hk₂ : k₀ ≤ N_t - 2) (hi₁ : 1 ≤ i₀) (hi₂ : i₀ ≤ N_x - 2)
    (f : ℕ → ℕ → ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x := by
  rw [integral_edgeStepInterp_basisMesh hT hL hNt hNx (by omega) (by omega) f,
    cellWidth_apply, ite_eq_right_iff.mpr (by omega),
    cellWidth_apply, ite_eq_right_iff.mpr (by omega), gridTimeStep_apply, gridSpaceStep_apply]; ring

private lemma basisMesh_cutoff_ne {T L : ℝ} {N_t N_x k₀ i₀ : ℕ} {c : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    (hk₀ : k₀ < N_t) (hi₀ : i₀ < N_x) {f : ℕ → ℕ → ℝ} (hf : f k₀ i₀ ≠ 0) (hc : c ≠ 1)
    (hw : cellWidth T N_t k₀ * cellWidth L N_x i₀ =
      c * gridTimeStep T N_t * gridSpaceStep L N_x) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      c * f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x ∧
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) ≠
        f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x := by
  have hval : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      c * f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x := by
    rw [integral_edgeStepInterp_basisMesh hT hL hNt hNx hk₀ hi₀ f, hw]; ring
  refine ⟨hval, fun heq ↦ hc ?_⟩
  have hprod : f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf (gridTimeStep_ne_zero hT hNt)) (gridSpaceStep_ne_zero hL hNx)
  have hmul : (c - 1) * (f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x) = 0 := by
    linarith [heq, hval]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hprod)

/-- Boundary-cutoff discrepancy at `k₀ ∈ {0, N_t - 1}` (with interior `1 ≤ i₀ ≤ N_x - 2`): the
exact `S_Π` basis integral equals `(1 / 2) * f k₀ i₀ * Δt * Δx` and differs from the un-halved
weight whenever `f k₀ i₀ ≠ 0`. -/
theorem integral_edgeStepInterp_basisMesh_timeBoundary_ne {T L : ℝ} {N_t N_x k₀ i₀ : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 3 ≤ N_x)
    (hk₀ : k₀ = 0 ∨ k₀ = N_t - 1) (hi₁ : 1 ≤ i₀) (hi₂ : i₀ ≤ N_x - 2)
    {f : ℕ → ℕ → ℝ} (hf : f k₀ i₀ ≠ 0) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      (1 / 2 : ℝ) * f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x ∧
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) ≠
        f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x :=
  basisMesh_cutoff_ne hT hL hNt (by omega) (by rcases hk₀ with rfl | rfl <;> omega) (by omega)
    hf (by norm_num) (by
      rw [cellWidth_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h),
        cellWidth_apply, ite_eq_right_iff.mpr (by omega), gridTimeStep_apply, gridSpaceStep_apply]
      ring)

/-- Corner-cutoff discrepancy (`k₀ ∈ {0, N_t - 1}` and `i₀ ∈ {0, N_x - 1}`): the exact `S_Π`
basis integral carries a `1 / 4` factor and differs from un-halved weights if `f k₀ i₀ ≠ 0`. -/
theorem integral_edgeStepInterp_basisMesh_corner_ne {T L : ℝ} {N_t N_x k₀ i₀ : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    (hk₀ : k₀ = 0 ∨ k₀ = N_t - 1) (hi₀ : i₀ = 0 ∨ i₀ = N_x - 1)
    {f : ℕ → ℕ → ℝ} (hf : f k₀ i₀ ≠ 0) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) =
      (1 / 4 : ℝ) * f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x ∧
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        edgeStepInterp T L N_t N_x f t x * edgeStepInterp T L N_t N_x (basisMesh k₀ i₀) t x) ≠
        f k₀ i₀ * gridTimeStep T N_t * gridSpaceStep L N_x :=
  basisMesh_cutoff_ne hT hL hNt hNx (by rcases hk₀ with rfl | rfl <;> omega)
    (by rcases hi₀ with rfl | rfl <;> omega) hf (by norm_num) (by
      rw [cellWidth_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h),
        cellWidth_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi₀ h),
        gridTimeStep_apply, gridSpaceStep_apply]
      ring)

/-- Concrete time-boundary evaluation on `[0, 1] × [0, 1]` with `N_t = 3`, `N_x = 3`, `k₀ = 0`,
`i₀ = 1`, and unit mesh function `f ≡ 1`: the exact `S_Π` basis integral equals
`(1 / 2) * gridTimeStep 1 3 * gridSpaceStep 1 3 = 1 / 8` and differs from the un-halved product
`(1 : ℝ) * gridTimeStep 1 3 * gridSpaceStep 1 3 = 1 / 4`. -/
theorem edgeStepInterp_timeBoundary_counterexample :
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        edgeStepInterp 1 1 3 3 (fun _ _ ↦ 1) t x *
          edgeStepInterp 1 1 3 3 (basisMesh 0 1) t x) =
      (1 / 2 : ℝ) * gridTimeStep 1 3 * gridSpaceStep 1 3 ∧
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        edgeStepInterp 1 1 3 3 (fun _ _ ↦ 1) t x *
          edgeStepInterp 1 1 3 3 (basisMesh 0 1) t x) = 1 / 8 ∧
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        edgeStepInterp 1 1 3 3 (fun _ _ ↦ 1) t x *
          edgeStepInterp 1 1 3 3 (basisMesh 0 1) t x) ≠
      (1 : ℝ) * gridTimeStep 1 3 * gridSpaceStep 1 3 := by
  obtain ⟨hval, hne⟩ := integral_edgeStepInterp_basisMesh_timeBoundary_ne
    (T := 1) (L := 1) (N_t := 3) (N_x := 3) (k₀ := 0) (i₀ := 1) (f := fun _ _ ↦ 1)
    one_pos one_pos (by omega) (by omega) (Or.inl rfl) (by omega) (by omega) one_ne_zero
  have h1 : (1 / 2 : ℝ) * 1 * gridTimeStep 1 3 * gridSpaceStep 1 3 =
      (1 / 2 : ℝ) * gridTimeStep 1 3 * gridSpaceStep 1 3 := by ring
  rw [h1] at hval
  refine ⟨hval, ?_, hne⟩
  rw [hval, gridTimeStep_apply, gridSpaceStep_apply]
  norm_num

/-- Exact four-edge boundary `L²((0, T) × ∂Ω)` inner product of two `S_Π`-interpolated mesh
functions on `(0, L₁) × (0, L₂)`. -/
def boundaryInterpInnerProd (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ) (f s : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
      edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i 0) t x₁ *
        edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i 0) t x₁) +
    (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
      edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i (N₂ - 1)) t x₁ *
        edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i (N₂ - 1)) t x₁) +
    (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
      edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k 0 j) t x₂ *
        edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k 0 j) t x₂) +
    (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
      edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k (N₁ - 1) j) t x₂ *
        edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k (N₁ - 1) j) t x₂)

/-- Function-level definition of `boundaryInterpInnerProd`. -/
lemma boundaryInterpInnerProd_def (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ) :
    boundaryInterpInnerProd T L₁ L₂ N_t N₁ N₂ = fun f s ↦
      (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
          edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i 0) t x₁ *
            edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i 0) t x₁) +
        (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
          edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i (N₂ - 1)) t x₁ *
            edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i (N₂ - 1)) t x₁) +
        (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
          edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k 0 j) t x₂ *
            edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k 0 j) t x₂) +
        (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
          edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k (N₁ - 1) j) t x₂ *
            edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k (N₁ - 1) j) t x₂) := by rfl

/-- Pointwise evaluation of `boundaryInterpInnerProd`. -/
lemma boundaryInterpInnerProd_apply (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ)
    (f s : ℕ → ℕ → ℕ → ℝ) :
    boundaryInterpInnerProd T L₁ L₂ N_t N₁ N₂ f s =
      (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
          edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i 0) t x₁ *
            edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i 0) t x₁) +
        (∫ t in (0 : ℝ)..T, ∫ x₁ in (0 : ℝ)..L₁,
          edgeStepInterp T L₁ N_t N₁ (fun k i ↦ f k i (N₂ - 1)) t x₁ *
            edgeStepInterp T L₁ N_t N₁ (fun k i ↦ s k i (N₂ - 1)) t x₁) +
        (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
          edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k 0 j) t x₂ *
            edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k 0 j) t x₂) +
        (∫ t in (0 : ℝ)..T, ∫ x₂ in (0 : ℝ)..L₂,
          edgeStepInterp T L₂ N_t N₂ (fun k j ↦ f k (N₁ - 1) j) t x₂ *
            edgeStepInterp T L₂ N_t N₂ (fun k j ↦ s k (N₁ - 1) j) t x₂) := by rfl

/-- Uniform-weight four-edge boundary quadrature rule on `(0, L₁) × (0, L₂)` over `N_t` time
layers (`0 ≤ k ≤ N_t - 1`) and `N₁ × N₂` spatial nodes (`0 .. N₁ - 1`, `0 .. N₂ - 1`), omitting
the spatial corners `0` and `N₁ - 1` (resp. `N₂ - 1`) via `Finset.Ico 1 (N₁ - 1)` and
`Finset.Ico 1 (N₂ - 1)`. -/
def approxBoundaryQuad (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ) (f s : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N₁ - 1),
      (f k i 0 * s k i 0 + f k i (N₂ - 1) * s k i (N₂ - 1)) *
        (gridTimeStep T N_t * gridSpaceStep L₁ N₁)) +
    (∑ k ∈ Finset.range N_t, ∑ j ∈ Finset.Ico 1 (N₂ - 1),
      (f k 0 j * s k 0 j + f k (N₁ - 1) j * s k (N₁ - 1) j) *
        (gridTimeStep T N_t * gridSpaceStep L₂ N₂))

/-- Function-level definition of `approxBoundaryQuad`. -/
lemma approxBoundaryQuad_def (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ) :
    approxBoundaryQuad T L₁ L₂ N_t N₁ N₂ = fun f s ↦
      (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N₁ - 1),
          (f k i 0 * s k i 0 + f k i (N₂ - 1) * s k i (N₂ - 1)) *
            (gridTimeStep T N_t * gridSpaceStep L₁ N₁)) +
        (∑ k ∈ Finset.range N_t, ∑ j ∈ Finset.Ico 1 (N₂ - 1),
          (f k 0 j * s k 0 j + f k (N₁ - 1) j * s k (N₁ - 1) j) *
            (gridTimeStep T N_t * gridSpaceStep L₂ N₂)) := by rfl

/-- Pointwise evaluation of `approxBoundaryQuad`. -/
@[simp, grind =] lemma approxBoundaryQuad_apply (T L₁ L₂ : ℝ) (N_t N₁ N₂ : ℕ)
    (f s : ℕ → ℕ → ℕ → ℝ) : approxBoundaryQuad T L₁ L₂ N_t N₁ N₂ f s =
      (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N₁ - 1),
          (f k i 0 * s k i 0 + f k i (N₂ - 1) * s k i (N₂ - 1)) *
            (gridTimeStep T N_t * gridSpaceStep L₁ N₁)) +
        (∑ k ∈ Finset.range N_t, ∑ j ∈ Finset.Ico 1 (N₂ - 1),
          (f k 0 j * s k 0 j + f k (N₁ - 1) j * s k (N₁ - 1) j) *
            (gridTimeStep T N_t * gridSpaceStep L₂ N₂)) := by rfl

private lemma abs_edgeQuad_sub_le {T L : ℝ} {N_t N_x : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x)
    {g : ℕ → ℕ → ℝ} {M : ℝ} (hM : ∀ k < N_t, ∀ i < N_x, |g k i| ≤ M) :
    |(∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        g k i * (cellWidth T N_t k * cellWidth L N_x i)) -
      (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N_x - 1),
        g k i * (gridTimeStep T N_t * gridSpaceStep L N_x))| ≤
      M * (L * gridTimeStep T N_t + T * gridSpaceStep L N_x) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by omega) 0 (by omega))
  set Δt := gridTimeStep T N_t; set Δx := gridSpaceStep L N_x
  have hΔt : 0 < Δt := gridTimeStep_pos hT hNt; have hΔx : 0 < Δx := gridSpaceStep_pos hL hNx
  have hsplit_i : Finset.range N_x = insert 0 (insert (N_x - 1) (Finset.Ico 1 (N_x - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit_k : Finset.range N_t = insert 0 (insert (N_t - 1) (Finset.Ico 1 (N_t - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hcw0 : cellWidth L N_x 0 = Δx / 2 := by simp [cellWidth_apply, Δx]
  have hcwN : cellWidth L N_x (N_x - 1) = Δx / 2 := by simp [cellWidth_apply, Δx]
  have hcw_in : ∀ i ∈ Finset.Ico 1 (N_x - 1), cellWidth L N_x i = Δx := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    rw [cellWidth_apply, ite_eq_right_iff.mpr (by omega), ← gridSpaceStep_apply]
  have h1 : ∀ k, (∑ i ∈ Finset.range N_x, g k i * (cellWidth T N_t k * cellWidth L N_x i)) =
      ((g k 0 + g k (N_x - 1)) * cellWidth T N_t k * (Δx / 2)) +
        ∑ i ∈ Finset.Ico 1 (N_x - 1), g k i * (cellWidth T N_t k * Δx) := fun k ↦ by
    rw [hsplit_i, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hcw0, hcwN,
      Finset.sum_congr rfl fun i hi ↦ by rw [hcw_in i hi] ]; ring
  have hdiff : (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        g k i * (cellWidth T N_t k * cellWidth L N_x i)) -
      (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N_x - 1), g k i * (Δt * Δx)) =
      (∑ k ∈ Finset.range N_t, (g k 0 + g k (N_x - 1)) * cellWidth T N_t k * (Δx / 2)) +
      (∑ i ∈ Finset.Ico 1 (N_x - 1), ∑ k ∈ Finset.range N_t,
        g k i * ((cellWidth T N_t k - Δt) * Δx)) := by
    simp_rw [h1, Finset.sum_add_distrib]
    rw [add_sub_assoc, Finset.sum_comm (s := Finset.range N_t)]; nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB1 : |∑ k ∈ Finset.range N_t, (g k 0 + g k (N_x - 1)) * cellWidth T N_t k * (Δx / 2)| ≤
      M * (T * Δx) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range N_t, |(g k 0 + g k (N_x - 1)) * cellWidth T N_t k * (Δx / 2)|
        ≤ ∑ k ∈ Finset.range N_t, M * (cellWidth T N_t k * Δx) := Finset.sum_le_sum fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk; have hwt := cellWidth_nonneg hT.le hNt k
          rw [abs_mul, abs_mul, abs_of_nonneg hwt, abs_of_pos (half_pos hΔx)]
          have hg2 : |g k 0 + g k (N_x - 1)| ≤ 2 * M := (abs_add_le _ _).trans
            (by linarith [hM k hk' 0 (by omega), hM k hk' (N_x - 1) (by omega)])
          calc _ = |g k 0 + g k (N_x - 1)| * (cellWidth T N_t k * (Δx / 2)) := by ring
            _ ≤ (2 * M) * (cellWidth T N_t k * (Δx / 2)) := by gcongr
            _ = _ := by ring
      _ = M * ((∑ k ∈ Finset.range N_t, cellWidth T N_t k) * Δx) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = M * (T * Δx) := by rw [sum_cellWidth hNt]
  have hB2 : |∑ i ∈ Finset.Ico 1 (N_x - 1), ∑ k ∈ Finset.range N_t,
      g k i * ((cellWidth T N_t k - Δt) * Δx)| ≤ M * (L * Δt) := by
    have ht_half : ∀ {k}, k = 0 ∨ k = N_t - 1 → |cellWidth T N_t k - Δt| = Δt / 2 := fun hk ↦ by
      rw [cellWidth_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← gridTimeStep_apply T N_t,
        show Δt / 2 - Δt = -(Δt / 2) by ring, abs_neg, abs_of_pos (half_pos hΔt)]
    have hsum_t : ∑ k ∈ Finset.range N_t, |cellWidth T N_t k - Δt| = Δt := by
      rw [hsplit_k, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ht_half (Or.inl rfl), ht_half (Or.inr rfl), Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          rw [cellWidth_apply, ite_eq_right_iff.mpr (by omega), ← gridTimeStep_apply T N_t]
          change |Δt - Δt| = 0; simp]; ring
    have hinner : ∀ i ∈ Finset.Ico 1 (N_x - 1),
        |∑ k ∈ Finset.range N_t, g k i * ((cellWidth T N_t k - Δt) * Δx)| ≤ M * (Δt * Δx) :=
      fun i hi ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| by
        have hi' : i < N_x := by rw [Finset.mem_Ico] at hi; omega
        calc ∑ k ∈ Finset.range N_t, |g k i * ((cellWidth T N_t k - Δt) * Δx)|
            ≤ ∑ k ∈ Finset.range N_t, M * (|cellWidth T N_t k - Δt| * Δx) :=
              Finset.sum_le_sum fun k hk ↦ by
                rw [abs_mul, abs_mul, abs_of_pos hΔx]
                exact mul_le_mul_of_nonneg_right (hM k (Finset.mem_range.mp hk) i hi')
                  (mul_nonneg (abs_nonneg _) hΔx.le)
          _ = M * ((∑ k ∈ Finset.range N_t, |cellWidth T N_t k - Δt|) * Δx) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = M * (Δt * Δx) := by rw [hsum_t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hinner).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, show N_x - 1 - 1 = N_x - 2 by omega, nsmul_eq_mul]
    have hnx2 : ((N_x - 2 : ℕ) : ℝ) * Δx ≤ L :=
      (mul_le_mul_of_nonneg_right (by rw [Nat.cast_sub hNx, Nat.cast_ofNat]; linarith)
        hΔx.le).trans_eq (mul_gridSpaceStep_pred hNx)
    nlinarith [mul_nonneg hM0 hΔt.le]
  rw [hdiff]; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_pairEdgeQuad_sub_le {T L : ℝ} {N_t N_x : ℕ}
    (hT : 0 < T) (hL : 0 < L) (hNt : 2 ≤ N_t) (hNx : 2 ≤ N_x) {g₁ g₂ : ℕ → ℕ → ℝ} {M : ℝ}
    (hM₁ : ∀ k < N_t, ∀ i < N_x, |g₁ k i| ≤ M) (hM₂ : ∀ k < N_t, ∀ i < N_x, |g₂ k i| ≤ M) :
    |((∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        g₁ k i * (cellWidth T N_t k * cellWidth L N_x i)) +
      (∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.range N_x,
        g₂ k i * (cellWidth T N_t k * cellWidth L N_x i))) -
      ∑ k ∈ Finset.range N_t, ∑ i ∈ Finset.Ico 1 (N_x - 1),
        (g₁ k i + g₂ k i) * (gridTimeStep T N_t * gridSpaceStep L N_x)| ≤
      2 * (M * (L * gridTimeStep T N_t + T * gridSpaceStep L N_x)) := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) by intros; ring]
  exact (abs_add_le _ _).trans
    (by linarith [abs_edgeQuad_sub_le hT hL hNt hNx hM₁, abs_edgeQuad_sub_le hT hL hNt hNx hM₂])

/-- Explicit `O(Δt + Δx₁ + Δx₂)` bound between the exact `S_Π` boundary integral and the uniform
corner-omitting quadrature sum on `(0, L₁) × (0, L₂)`. -/
theorem abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le {T L₁ L₂ : ℝ} {N_t N₁ N₂ : ℕ}
    (hT : 0 < T) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hNt : 2 ≤ N_t) (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {f s : ℕ → ℕ → ℕ → ℝ} {M : ℝ}
    (hM : ∀ k < N_t, ∀ i < N₁, ∀ j < N₂, |f k i j * s k i j| ≤ M) :
    |boundaryInterpInnerProd T L₁ L₂ N_t N₁ N₂ f s - approxBoundaryQuad T L₁ L₂ N_t N₁ N₂ f s| ≤
      M * (2 * (L₁ + L₂) * gridTimeStep T N_t +
        2 * T * gridSpaceStep L₁ N₁ + 2 * T * gridSpaceStep L₂ N₂) := by
  rw [boundaryInterpInnerProd_apply, approxBoundaryQuad_apply,
    integral_edgeStepInterp_mul hT hL₁ hNt hN₁, integral_edgeStepInterp_mul hT hL₁ hNt hN₁,
    integral_edgeStepInterp_mul hT hL₂ hNt hN₂, integral_edgeStepInterp_mul hT hL₂ hNt hN₂]
  have h12 := abs_pairEdgeQuad_sub_le hT hL₁ hNt hN₁
    (fun k hk i hi ↦ hM k hk i hi 0 (by omega)) (fun k hk i hi ↦ hM k hk i hi (N₂ - 1) (by omega))
  have h34 := abs_pairEdgeQuad_sub_le hT hL₂ hNt hN₂
    (fun k hk j hj ↦ hM k hk 0 (by omega) j hj) (fun k hk j hj ↦ hM k hk (N₁ - 1) (by omega) j hj)
  rw [show ∀ a b c d q₁ q₂ : ℝ, (a + b + c + d) - (q₁ + q₂) = ((a + b) - q₁) + ((c + d) - q₂) by
    intros; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Convergence of the uniform corner-omitting quadrature sum to the exact `S_Π` integral as
`N_t, N₁, N₂ → ∞`. -/
theorem tendsto_boundaryInterpInnerProd_sub_approxBoundaryQuad {T L₁ L₂ : ℝ}
    (hT : 0 < T) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (f s : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {M : ℝ}
    (hM : ∀ N_t N₁ N₂, 2 ≤ N_t → 2 ≤ N₁ → 2 ≤ N₂ →
      ∀ k < N_t, ∀ i < N₁, ∀ j < N₂, |f N_t N₁ N₂ k i j * s N_t N₁ N₂ k i j| ≤ M) :
    Tendsto (fun N : ℕ × ℕ × ℕ ↦
        boundaryInterpInnerProd T L₁ L₂ N.1 N.2.1 N.2.2 (f N.1 N.2.1 N.2.2) (s N.1 N.2.1 N.2.2) -
          approxBoundaryQuad T L₁ L₂ N.1 N.2.1 N.2.2 (f N.1 N.2.1 N.2.2) (s N.1 N.2.1 N.2.2))
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
  have ht1 : Tendsto (fun N : ℕ × ℕ × ℕ ↦ 2 * (L₁ + L₂) * gridTimeStep T N.1)
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
    simpa using ((tendsto_gridTimeStep T).comp tendsto_fst).const_mul (2 * (L₁ + L₂))
  have ht2 : Tendsto (fun N : ℕ × ℕ × ℕ ↦ 2 * T * gridSpaceStep L₁ N.2.1)
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
    simpa using ((tendsto_gridSpaceStep L₁).comp (tendsto_fst.comp tendsto_snd)).const_mul (2 * T)
  have ht3 : Tendsto (fun N : ℕ × ℕ × ℕ ↦ 2 * T * gridSpaceStep L₂ N.2.2)
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
    simpa using ((tendsto_gridSpaceStep L₂).comp (tendsto_snd.comp tendsto_snd)).const_mul (2 * T)
  have hlim : Tendsto (fun N : ℕ × ℕ × ℕ ↦ M * (2 * (L₁ + L₂) * gridTimeStep T N.1 +
      2 * T * gridSpaceStep L₁ N.2.1 + 2 * T * gridSpaceStep L₂ N.2.2))
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
    simpa using ((ht1.add ht2).add ht3).const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  exact ((eventually_ge_atTop 2).prod_mk ((eventually_ge_atTop 2).prod_mk
    (eventually_ge_atTop 2))).mono fun N ⟨hNt, hN₁, hN₂⟩ ↦
      abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le hT hL₁ hL₂ hNt hN₁ hN₂
        (hM N.1 N.2.1 N.2.2 hNt hN₁ hN₂)

end BoundaryQuadrature

end Papers.arxiv_2208_13910
