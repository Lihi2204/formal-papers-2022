module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_01432.Defs
public import Papers.arxiv_2203_01432.DieOutTeam

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Species Two-Resource Model, Half-Plane Regimes, and Oscillating Witness

This module formalizes the Section 2 example and Example 2 (`ex specific`, Fig. `fig:3 half planes`)
of Naghmeh Akhavan and James A. Yorke, *"Extinction of multiple populations and a team of Die-out
Lyapunov functions"* (`arXiv:2203.01432`, *SIAM J. Appl. Dyn. Syst.* 2023), using standard Lean
axioms:

- The `3 × 2` interaction matrix `ex3x2S` with 1-dimensional left null space spanned by
  `(2, -5, 1)`, half-planes `ℋ₁, ℋ₂, ℋ₃`, intersection region `G = ℋ₁ ∩ ℋ₂ ∩ ℋ₃`, and the
  constant-`Z` boundedness, divergence-outside-`G`, and interior-extinction characterization.
- Bifurcation coexistence at `c₂ = -3 / 5` (`Z₀ = (1 / 5, 2 / 5)`).
- Panel A (`c₂ < -3 / 5`): exponential die-out of `x₂` and persistence of `(x₁, x₃)` at
  `(1 / 5, 2 / 5)`.
- Panel B (`-3 / 5 < c₂`, and `-3 / 5 < c₂ < -1 / 2`): exponential die-out of `min (x₁, x₃)` and
  characterization + uniqueness of the two persistence vertices `∂ℋ₁ ∩ ∂ℋ₂` and `∂ℋ₂ ∩ ∂ℋ₃`.
- Panel C (`-1 / 3 < c₂ < 0`): exponential die-out of both `x₁` and `x₃` on `G ∩ 𝒫`, with `x₂`
  persisting on `∂ℋ₂ ∩ G ∩ 𝒫`.
- Panel D (`c₂ = -11 / 20`): explicit smooth strictly positive oscillating-resource witness where
  `min (x₁, x₃) ≤ exp (-t / 12)` yet neither `x₁` nor `x₃` converges to `0`.

## Main declarations

- `Papers.arxiv_2203_01432.ex3x2S`, `Papers.arxiv_2203_01432.ex3x2C`,
  `Papers.arxiv_2203_01432.ex3x2Nu`, `Papers.arxiv_2203_01432.ex3x2HalfPlane1`,
  `Papers.arxiv_2203_01432.ex3x2HalfPlane2`, `Papers.arxiv_2203_01432.ex3x2HalfPlane3`,
  `Papers.arxiv_2203_01432.ex3x2RegionG`, `Papers.arxiv_2203_01432.ex3x2PanelBVertex12`,
  `Papers.arxiv_2203_01432.ex3x2PanelBVertex23`.
- `Papers.arxiv_2203_01432.ex3x2_nullSpace_eq_span`,
  `Papers.arxiv_2203_01432.ex3x2_sec2_logLyapunov_and_lieDeriv`,
  `Papers.arxiv_2203_01432.ex3x2_bifurcation_coexistence`,
  `Papers.arxiv_2203_01432.ex3x2_panelA_x2_diesOut`,
  `Papers.arxiv_2203_01432.ex3x2_panelB_min_x1_x3_diesOut`,
  `Papers.arxiv_2203_01432.ex3x2_constantZ_regionG_characterization`,
  `Papers.arxiv_2203_01432.ex3x2_panelB_two_vertices`,
  `Papers.arxiv_2203_01432.ex3x2_panelC_only_x2_persists`,
  `Papers.arxiv_2203_01432.ex3x2_panelD_oscillating_witness`.

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- Section 2 Example (`intro null vec`, `must die`): `ex3x2_nullSpace_eq_span`,
  `ex3x2_sec2_logLyapunov_and_lieDeriv`, `ex3x2_panelB_min_x1_x3_diesOut`.
- Example 2 (`ex specific`, `ineq:3d`, Fig. `fig:3 half planes` Panels A, B, C, D):
  `ex3x2RegionG`, `ex3x2_constantZ_regionG_characterization`, `ex3x2_bifurcation_coexistence`,
  `ex3x2_panelA_x2_diesOut`, `ex3x2_panelB_min_x1_x3_diesOut`, `ex3x2_panelB_two_vertices`,
  `ex3x2_panelC_only_x2_persists`, `ex3x2_panelD_oscillating_witness`.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-! ### Shared Analytical Helpers -/

section Helpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2

private lemma tendsto_exp_sub_mul_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (a - b * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -b * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ a + -b * t) atTop atBot :=
    tendsto_atBot_add_const_left atTop a h1
  convert Real.tendsto_exp_atBot.comp h2 using 1
  ext t
  simp only [Function.comp_apply]
  ring_nf

private lemma tendsto_zero_of_nonneg_le_exp {f : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (h0 : ∀ t ≥ 0, 0 ≤ f t) (hle : ∀ t ≥ 0, f t ≤ Real.exp (a - b * t)) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ h0 t ht)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hle t ht)
    (tendsto_exp_sub_mul_atTop hb)

private lemma not_tendsto_zero_of_unit_peaks {f : ℝ → ℝ} {seq : ℕ → ℝ}
    (htop : Tendsto seq atTop atTop) (hpeak : ∀ n : ℕ, f (seq n) = 1) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro hlim
  have hsub : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 0) := hlim.comp htop
  rw [show (fun n : ℕ ↦ f (seq n)) = fun _ ↦ 1 from funext hpeak] at hsub
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)

private lemma mem_frontier_affineHalfPlane {a b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0) {Z : Fin 2 → ℝ}
    (heq : a + b * Z 0 + c * Z 1 = 0) :
    Z ∈ frontier {W : Fin 2 → ℝ | a + b * W 0 + c * W 1 ≤ 0} := by
  refine ⟨subset_closure (show a + b * Z 0 + c * Z 1 ≤ 0 by linarith), fun hZ_int ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hZ_int)
  have hsq : 0 < b ^ 2 + c ^ 2 := by
    rcases hbc with hb | hc
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (sq_nonneg c)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg b) (sq_pos_of_ne_zero hc)
  let M : ℝ := |b| + |c| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let W : Fin 2 → ℝ := ![Z 0 + δ * b, Z 1 + δ * c]
  have hW_ball : W ∈ Metric.ball Z ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change |Z 0 + δ * b - Z 0| < ε
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      calc δ * |b| ≤ δ * M := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c]) hδ.le
        _ = ε / 2 := by dsimp only [δ]; field_simp [hM.ne']
        _ < ε := half_lt_self hε
    · change |Z 1 + δ * c - Z 1| < ε
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      calc δ * |c| ≤ δ * M := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg b]) hδ.le
        _ = ε / 2 := by dsimp only [δ]; field_simp [hM.ne']
        _ < ε := half_lt_self hε
  have hW_in : a + b * W 0 + c * W 1 ≤ 0 := hball hW_ball
  have hcalc : a + b * W 0 + c * W 1 = (a + b * Z 0 + c * Z 1) + δ * (b ^ 2 + c ^ 2) := by
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  linarith [mul_pos hδ hsq]

end Helpers

/-! ### Part 1: Section 2 Example & Example 2 (`ex specific`) -/

section Ex3x2

/-- The `3 × 2` three-predator two-resource interaction matrix `S` with rows `(1, 2)`, `(1, 1)`,
and `(3, 1)`. -/
def ex3x2S : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 3 | 2, 1 => 1

/-- Definitional unfolding of `ex3x2S`. -/
theorem ex3x2S_def : ex3x2S = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 : ℝ) | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 3 | 2, 1 => 1 := by rfl

@[simp, grind =]
theorem ex3x2S_apply (i : Fin 3) (j : Fin 2) : ex3x2S i j = match i, j with
    | 0, 0 => (1 : ℝ) | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 3 | 2, 1 => 1 := by rfl

/-- Parameterized growth-rate vector `C = (-1, c₂, -1)` for `ex3x2S`. -/
def ex3x2C (c₂ : ℝ) : Fin 3 → ℝ := ![-1, c₂, -1]

/-- Definitional unfolding of `ex3x2C`. -/
theorem ex3x2C_def (c₂ : ℝ) : ex3x2C c₂ = ![-1, c₂, -1] := by rfl

@[simp, grind =]
theorem ex3x2C_apply (c₂ : ℝ) (i : Fin 3) : ex3x2C c₂ i = (![-1, c₂, -1] : Fin 3 → ℝ) i := by rfl

/-- Generator `ν = (2, -5, 1)` of the 1-dimensional left null space of `ex3x2S`. -/
def ex3x2Nu : Fin 3 → ℝ := ![2, -5, 1]

/-- Definitional unfolding of `ex3x2Nu`. -/
theorem ex3x2Nu_def : ex3x2Nu = ![2, -5, 1] := by rfl

@[simp, grind =]
theorem ex3x2Nu_apply (i : Fin 3) : ex3x2Nu i = (![2, -5, 1] : Fin 3 → ℝ) i := by rfl

/-- Half-plane `ℋ₁ = {(z₁, z₂) | -1 + z₁ + 2 z₂ ≤ 0}` where `x₁' ≤ 0`. -/
def ex3x2HalfPlane1 : Set (Fin 2 → ℝ) := {Z | -1 + Z 0 + 2 * Z 1 ≤ 0}

/-- Definitional unfolding of `ex3x2HalfPlane1`. -/
theorem ex3x2HalfPlane1_def : ex3x2HalfPlane1 = {Z : Fin 2 → ℝ | -1 + Z 0 + 2 * Z 1 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_ex3x2HalfPlane1_iff {Z : Fin 2 → ℝ} :
    Z ∈ ex3x2HalfPlane1 ↔ -1 + Z 0 + 2 * Z 1 ≤ 0 := by rfl

/-- Half-plane `ℋ₂ = {(z₁, z₂) | c₂ + z₁ + z₂ ≤ 0}` where `x₂' ≤ 0`. -/
def ex3x2HalfPlane2 (c₂ : ℝ) : Set (Fin 2 → ℝ) := {Z | c₂ + Z 0 + Z 1 ≤ 0}

/-- Definitional unfolding of `ex3x2HalfPlane2`. -/
theorem ex3x2HalfPlane2_def (c₂ : ℝ) :
    ex3x2HalfPlane2 c₂ = {Z : Fin 2 → ℝ | c₂ + Z 0 + Z 1 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_ex3x2HalfPlane2_iff {c₂ : ℝ} {Z : Fin 2 → ℝ} :
    Z ∈ ex3x2HalfPlane2 c₂ ↔ c₂ + Z 0 + Z 1 ≤ 0 := by rfl

/-- Half-plane `ℋ₃ = {(z₁, z₂) | -1 + 3 z₁ + z₂ ≤ 0}` where `x₃' ≤ 0`. -/
def ex3x2HalfPlane3 : Set (Fin 2 → ℝ) := {Z | -1 + 3 * Z 0 + Z 1 ≤ 0}

/-- Definitional unfolding of `ex3x2HalfPlane3`. -/
theorem ex3x2HalfPlane3_def : ex3x2HalfPlane3 = {Z : Fin 2 → ℝ | -1 + 3 * Z 0 + Z 1 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_ex3x2HalfPlane3_iff {Z : Fin 2 → ℝ} :
    Z ∈ ex3x2HalfPlane3 ↔ -1 + 3 * Z 0 + Z 1 ≤ 0 := by rfl

/-- The left null space of `ex3x2S` is the 1-dimensional line spanned by `ex3x2Nu = ![2, -5, 1]`,
which lies in `team ex3x2S` and satisfies `ex3x2Nu · ex3x2C c₂ = -3 - 5 * c₂` (`-8 < 0` at
`c₂ = 1`). -/
theorem ex3x2_nullSpace_eq_span :
    nullSpace ex3x2S = Submodule.span ℝ {ex3x2Nu} ∧
      Module.finrank ℝ (nullSpace ex3x2S) = 1 ∧
      ex3x2Nu ∈ team ex3x2S ∧
      (∀ c₂ : ℝ, dotProduct ex3x2Nu (ex3x2C c₂) = -3 - 5 * c₂) ∧
      dotProduct ex3x2Nu (ex3x2C 1) = -8 := by
  have hnu_mem : ex3x2Nu ∈ nullSpace ex3x2S := by
    rw [mem_nullSpace_iff]
    exact funext <| Fin.forall_fin_two.mpr ⟨by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x2S_apply, ex3x2Nu_apply]
      norm_num, by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x2S_apply, ex3x2Nu_apply]
      norm_num⟩
  have hspan : nullSpace ex3x2S = Submodule.span ℝ {ex3x2Nu} := by
    apply le_antisymm
    · intro ν hν
      rw [mem_nullSpace_iff] at hν
      have h0 : ν 0 + ν 1 + 3 * ν 2 = 0 := by
        have h := congrFun hν 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x2S_apply] at h
        linarith
      have h1 : 2 * ν 0 + ν 1 + ν 2 = 0 := by
        have h := congrFun hν 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex3x2S_apply] at h
        linarith
      refine Submodule.mem_span_singleton.mpr ⟨ν 2, funext <| forall_fin3 ?_ ?_ ?_⟩
      · simp [ex3x2Nu_apply]; linarith
      · simp [ex3x2Nu_apply]; linarith
      · simp [ex3x2Nu_apply]
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hnu_mem)
  have hnu_ne : ex3x2Nu ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp [ex3x2Nu_apply] at h2
  have hteam : ex3x2Nu ∈ team ex3x2S := by
    rw [mem_team_iff_minimal_support]
    refine ⟨hnu_mem, hnu_ne, fun η hη hη_ne _ ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hη) with ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; exact hη_ne (zero_smul ℝ ex3x2Nu)
    ext i; simp [Function.mem_support, hc]
  have hdot : ∀ c₂ : ℝ, dotProduct ex3x2Nu (ex3x2C c₂) = -3 - 5 * c₂ := fun c₂ ↦ by
    simp [dotProduct, Fin.sum_univ_three, ex3x2Nu_apply, ex3x2C_apply]; ring
  exact ⟨hspan, by rw [hspan, finrank_span_singleton hnu_ne], hteam, hdot, by
    rw [hdot 1]; norm_num⟩

/-- Logarithmic Lyapunov formula `2 log x₁ - 5 log x₂ + log x₃` for `ex3x2Nu` and constant Lie
derivative `-8` at `c₂ = 1`. -/
theorem ex3x2_sec2_logLyapunov_and_lieDeriv (Z : Fin 2 → ℝ) {X : Fin 3 → ℝ}
    (hX : X ∈ posOrthant 3) :
    logLyapunov ex3x2Nu X = 2 * Real.log (X 0) - 5 * Real.log (X 1) + Real.log (X 2) ∧
      ODE.orbitalDeriv (logLyapunov ex3x2Nu) (resourceVectorField ex3x2S (ex3x2C 1) Z) X = -8 := by
  refine ⟨by simp [logLyapunov_apply, Fin.sum_univ_three, ex3x2Nu_apply]; ring, ?_⟩
  have hnu_mem : ex3x2Nu ∈ nullSpace ex3x2S :=
    ex3x2_nullSpace_eq_span.1 ▸ Submodule.subset_span (Set.mem_singleton ex3x2Nu)
  rw [lieDeriv_logLyapunov_resource hnu_mem Z hX, ex3x2_nullSpace_eq_span.2.2.2.2]

/-- Bifurcation coexistence at `c₂ = -3 / 5`: at `Z₀ = ![1 / 5, 2 / 5]`,
`ex3x2Nu · ex3x2C (-3 / 5) = 0`, `Z₀` lies on the frontier of all three half-planes `ℋ₁, ℋ₂, ℋ₃`,
and every constant positive `x₀ ∈ posOrthant 3` is a doubly bounded solution. -/
theorem ex3x2_bifurcation_coexistence :
    let Z₀ : Fin 2 → ℝ := ![1 / 5, 2 / 5]
    dotProduct ex3x2Nu (ex3x2C (-3 / 5)) = 0 ∧
      Z₀ ∈ posOrthant 2 ∧
      Z₀ ∈ frontier ex3x2HalfPlane1 ∧
      Z₀ ∈ frontier (ex3x2HalfPlane2 (-3 / 5)) ∧
      Z₀ ∈ frontier ex3x2HalfPlane3 ∧
      ∀ x₀ ∈ posOrthant 3,
        IsDoublyBoundedSolution ex3x2S (ex3x2C (-3 / 5)) (fun _ ↦ Z₀) (fun _ ↦ x₀) := by
  dsimp only
  let Z₀ : Fin 2 → ℝ := ![1 / 5, 2 / 5]
  have hdot : dotProduct ex3x2Nu (ex3x2C (-3 / 5)) = 0 := by
    rw [ex3x2_nullSpace_eq_span.2.2.2.1]; norm_num
  have hZ₀_pos : Z₀ ∈ posOrthant 2 :=
    mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr ⟨by simp [Z₀], by simp [Z₀]⟩
  have hH1 : Z₀ ∈ frontier ex3x2HalfPlane1 := by
    rw [ex3x2HalfPlane1_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show (-1 : ℝ) + 1 * Z₀ 0 + 2 * Z₀ 1 = 0 by simp [Z₀]; norm_num)
  have hH2 : Z₀ ∈ frontier (ex3x2HalfPlane2 (-3 / 5)) := by
    rw [ex3x2HalfPlane2_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show (-3 / 5 : ℝ) + 1 * Z₀ 0 + 1 * Z₀ 1 = 0 by simp [Z₀]; norm_num)
  have hH3 : Z₀ ∈ frontier ex3x2HalfPlane3 := by
    rw [ex3x2HalfPlane3_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inr one_ne_zero)
      (show (-1 : ℝ) + 3 * Z₀ 0 + 1 * Z₀ 1 = 0 by simp [Z₀]; norm_num)
  refine ⟨hdot, hZ₀_pos, hH1, hH2, hH3, fun x₀ hx₀ ↦ ?_⟩
  have hvf : resourceVectorField ex3x2S (ex3x2C (-3 / 5)) Z₀ x₀ = 0 :=
    funext <| forall_fin3
      (by simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ex3x2S_apply, ex3x2C_apply, Z₀]; norm_num)
      (by simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ex3x2S_apply, ex3x2C_apply, Z₀]; norm_num)
      (by simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ex3x2S_apply, ex3x2C_apply, Z₀]; norm_num)
  have hsol : IsPosResourceSolution ex3x2S (ex3x2C (-3 / 5)) (fun _ ↦ Z₀) (fun _ ↦ x₀) := by
    rw [isPosResourceSolution_iff, isResourceSolutionOn_iff]
    exact ⟨continuousOn_const, fun _ _ ↦ hx₀, fun t _ ↦ hvf ▸ hasDerivWithinAt_const t (Ici 0) x₀⟩
  let β : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 3 ↦ max (x₀ i) (x₀ i)⁻¹) + 1
  have hβ_pos : 0 < β := by
    have h0 : x₀ 0 ≤ max (x₀ 0) (x₀ 0)⁻¹ := le_max_left _ _
    have hsup := Finset.le_sup'
      (fun i : Fin 3 ↦ max (x₀ i) (x₀ i)⁻¹) (Finset.mem_univ (0 : Fin 3))
    linarith [mem_posOrthant_iff.mp hx₀ 0]
  refine isDoublyBoundedSolution_iff.mpr ⟨hsol, β, hβ_pos, fun _ _ i ↦ ?_⟩
  have hsup := Finset.le_sup' (fun k : Fin 3 ↦ max (x₀ k) (x₀ k)⁻¹) (Finset.mem_univ i)
  have hlt : x₀ i < β := by linarith [le_max_left (x₀ i) (x₀ i)⁻¹]
  have hinv_lt : (x₀ i)⁻¹ < β := by linarith [le_max_right (x₀ i) (x₀ i)⁻¹]
  have hxi : 0 < x₀ i := mem_posOrthant_iff.mp hx₀ i
  refine ⟨(div_lt_iff₀ hβ_pos).mpr ?_, hlt⟩
  calc (1 : ℝ) = x₀ i * (x₀ i)⁻¹ := (mul_inv_cancel₀ hxi.ne').symm
    _ < x₀ i * β := mul_lt_mul_of_pos_left hinv_lt hxi

/-- Sub-bifurcation regime `c₂ < -3 / 5`: `ex3x2Nu · ex3x2C c₂ > 0`, so for every bounded positive
resource solution, `x₂` (`X t 1`) dies out exponentially fast; meanwhile at `Z₀ = ![1 / 5, 2 / 5]`
there is a bounded positive solution with `x₁(t) = x₃(t) = 1` constant and
`x₂(t) = exp ((c₂ + 3 / 5) * t) → 0`. -/
theorem ex3x2_panelA_x2_diesOut {c₂ : ℝ} (hc₂ : c₂ < -3 / 5) :
    0 < dotProduct ex3x2Nu (ex3x2C c₂) ∧
      (∀ (Z : ℝ → Fin 2 → ℝ) (X : ℝ → Fin 3 → ℝ) (β : ℝ),
        IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) Z X β →
          (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, X t 1 ≤ Real.exp (a - b * t)) ∧
            Tendsto (fun t ↦ X t 1) atTop (𝓝 0)) ∧
      ∃ X : ℝ → Fin 3 → ℝ,
        IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ ![1 / 5, 2 / 5]) X 1 ∧
          (∀ t ≥ 0, X t 0 = 1 ∧ X t 2 = 1 ∧ X t 1 = Real.exp ((c₂ + 3 / 5) * t)) ∧
          Tendsto (fun t ↦ X t 1) atTop (𝓝 0) := by
  have hdot_pos : 0 < dotProduct ex3x2Nu (ex3x2C c₂) := by
    rw [ex3x2_nullSpace_eq_span.2.2.2.1]; linarith
  have hnu_mem : ex3x2Nu ∈ nullSpace ex3x2S :=
    ex3x2_nullSpace_eq_span.1 ▸ Submodule.subset_span (Set.mem_singleton ex3x2Nu)
  have hposSupp : posSupport (-ex3x2Nu) = {(1 : Fin 3)} := by
    ext i
    rw [mem_posSupport_iff, Finset.mem_singleton]
    revert i
    exact forall_fin3 (by simp [ex3x2Nu_apply]) (by simp [ex3x2Nu_apply])
      (by simp [ex3x2Nu_apply])
  refine ⟨hdot_pos, fun Z X β hX ↦ ?_, ?_⟩
  · have hneg_dot : dotProduct (-ex3x2Nu) (ex3x2C c₂) < 0 := by
      simpa [neg_dotProduct] using hdot_pos
    obtain ⟨hP, hb_pos, hdecay⟩ :=
      lemma_dieOut_lyapunov hX ((nullSpace ex3x2S).neg_mem hnu_mem) hneg_dot
    have hbound : ∀ t ≥ 0, X t 1 ≤
        Real.exp (dieOutA (-ex3x2Nu) (X 0) β - dieOutB (-ex3x2Nu) (ex3x2C c₂) * t) :=
      fun t ht ↦ by simpa [hposSupp] using hdecay t ht
    have hXpos := (isResourceSolutionOn_iff.mp
      (isPosResourceSolution_iff.mp (isBoundedPosResourceSolution_iff.mp hX).1)).2.1
    have hnonneg : ∀ t ≥ 0, 0 ≤ X t 1 := fun t ht ↦ (mem_posOrthant_iff.mp (hXpos t ht) 1).le
    exact ⟨⟨dieOutA (-ex3x2Nu) (X 0) β, dieOutB (-ex3x2Nu) (ex3x2C c₂), hb_pos, hbound⟩,
      tendsto_zero_of_nonneg_le_exp hb_pos hnonneg hbound⟩
  · let X : ℝ → Fin 3 → ℝ := fun t ↦ ![1, Real.exp ((c₂ + 3 / 5) * t), 1]
    have hrate : c₂ + 3 / 5 < 0 := by linarith
    refine ⟨X, ?_, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
    · rw [isBoundedPosResourceSolution_iff, isPosResourceSolution_iff, isResourceSolutionOn_iff]
      refine ⟨⟨continuousOn_const, fun t _ ↦ mem_posOrthant_iff.mpr <|
          forall_fin3 (by simp [X]) (Real.exp_pos _) (by simp [X]), fun t _ ↦ ?_⟩,
        fun t ht ↦ forall_fin3 (by simp [X])
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hrate.le ht)) (by simp [X])⟩
      refine hasDerivWithinAt_pi.mpr <| forall_fin3 ?_ ?_ ?_
      · have h0 : resourceVectorField ex3x2S (ex3x2C c₂) ![1 / 5, 2 / 5] (X t) 0 = 0 := by
          simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ex3x2S_apply, ex3x2C_apply, X]; ring
        exact h0 ▸ hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
      · have h1 : resourceVectorField ex3x2S (ex3x2C c₂) ![1 / 5, 2 / 5] (X t) 1 =
            Real.exp ((c₂ + 3 / 5) * t) * (c₂ + 3 / 5) := by
          simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ex3x2S_apply, ex3x2C_apply, X]; ring
        have hlin : HasDerivAt (fun s : ℝ ↦ (c₂ + 3 / 5) * s) (c₂ + 3 / 5) t := by
          simpa using (hasDerivAt_id t).const_mul (c₂ + 3 / 5)
        exact h1 ▸ ((Real.hasDerivAt_exp _).comp t hlin).hasDerivWithinAt
      · have h2 : resourceVectorField ex3x2S (ex3x2C c₂) ![1 / 5, 2 / 5] (X t) 2 = 0 := by
          simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ex3x2S_apply, ex3x2C_apply, X]; ring
        exact h2 ▸ hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
    · convert tendsto_exp_sub_mul_atTop (a := 0) (neg_pos.mpr hrate) using 1
      ext t
      simp [X]
      ring

/-- Super-bifurcation regime `-3 / 5 < c₂`: `ex3x2Nu · ex3x2C c₂ < 0`, so for every bounded
positive resource solution, `min (X t 0) (X t 2)` dies out exponentially fast and converges to
`0`. -/
theorem ex3x2_panelB_min_x1_x3_diesOut {c₂ : ℝ} (hc₂ : -3 / 5 < c₂) :
    dotProduct ex3x2Nu (ex3x2C c₂) < 0 ∧
      ∀ (Z : ℝ → Fin 2 → ℝ) (X : ℝ → Fin 3 → ℝ) (β : ℝ),
        IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) Z X β →
          (∃ a b : ℝ, 0 < b ∧ ∀ t ≥ 0, min (X t 0) (X t 2) ≤ Real.exp (a - b * t)) ∧
            Tendsto (fun t ↦ min (X t 0) (X t 2)) atTop (𝓝 0) := by
  have hdot_neg : dotProduct ex3x2Nu (ex3x2C c₂) < 0 := by
    rw [ex3x2_nullSpace_eq_span.2.2.2.1]; linarith
  have hnu_mem : ex3x2Nu ∈ nullSpace ex3x2S :=
    ex3x2_nullSpace_eq_span.1 ▸ Submodule.subset_span (Set.mem_singleton ex3x2Nu)
  have hposSupp : posSupport ex3x2Nu = {(0 : Fin 3), (2 : Fin 3)} := by
    ext i
    rw [mem_posSupport_iff, Finset.mem_insert, Finset.mem_singleton]
    revert i
    exact forall_fin3 (by simp [ex3x2Nu_apply]) (by simp [ex3x2Nu_apply])
      (by simp [ex3x2Nu_apply])
  refine ⟨hdot_neg, fun Z X β hX ↦ ?_⟩
  obtain ⟨hP, hb_pos, hdecay⟩ := lemma_dieOut_lyapunov hX hnu_mem hdot_neg
  have hbound : ∀ t ≥ 0, min (X t 0) (X t 2) ≤
      Real.exp (dieOutA ex3x2Nu (X 0) β - dieOutB ex3x2Nu (ex3x2C c₂) * t) :=
    fun t ht ↦ by simpa [hposSupp] using hdecay t ht
  have hXpos := (isResourceSolutionOn_iff.mp
    (isPosResourceSolution_iff.mp (isBoundedPosResourceSolution_iff.mp hX).1)).2.1
  have hnonneg : ∀ t ≥ 0, 0 ≤ min (X t 0) (X t 2) := fun t ht ↦
    le_min (mem_posOrthant_iff.mp (hXpos t ht) 0).le (mem_posOrthant_iff.mp (hXpos t ht) 2).le
  exact ⟨⟨dieOutA ex3x2Nu (X 0) β, dieOutB ex3x2Nu (ex3x2C c₂), hb_pos, hbound⟩,
    tendsto_zero_of_nonneg_le_exp hb_pos hnonneg hbound⟩

/-- Oscillating log-amplitude `f(t) = -(t / 16) * (1 - cos ((1 / 2) * log (t + 1)))` for the
smooth non-convergence witness. -/
noncomputable def ex3x2PanelDF (t : ℝ) : ℝ :=
  -(t / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1)))

/-- Definitional unfolding of `ex3x2PanelDF`. -/
theorem ex3x2PanelDF_def :
    ex3x2PanelDF = fun t ↦ -(t / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1))) := by rfl

@[simp, grind =]
theorem ex3x2PanelDF_apply (t : ℝ) :
    ex3x2PanelDF t = -(t / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1))) := by rfl

/-- First resource component `z₁(t) = 1 / 10 - f'(t)` for the smooth oscillating forcing. -/
noncomputable def ex3x2PanelDZ₁ (t : ℝ) : ℝ :=
  1 / 10 -
    (-(1 / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1))) -
      (t / (32 * (t + 1))) * Real.sin ((1 / 2) * Real.log (t + 1)))

/-- Definitional unfolding of `ex3x2PanelDZ₁`. -/
theorem ex3x2PanelDZ₁_def : ex3x2PanelDZ₁ = fun t ↦ 1 / 10 -
    (-(1 / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1))) -
      (t / (32 * (t + 1))) * Real.sin ((1 / 2) * Real.log (t + 1))) := by rfl

@[simp, grind =]
theorem ex3x2PanelDZ₁_apply (t : ℝ) : ex3x2PanelDZ₁ t = 1 / 10 -
    (-(1 / 16) * (1 - Real.cos ((1 / 2) * Real.log (t + 1))) -
      (t / (32 * (t + 1))) * Real.sin ((1 / 2) * Real.log (t + 1))) := by rfl

/-- Smooth strictly positive oscillating resource forcing `Z(t) = (z₁(t), 11 / 20 - z₁(t))` on
`∂ℋ₂` at `c₂ = -11 / 20`. -/
noncomputable def ex3x2PanelDZ (t : ℝ) : Fin 2 → ℝ :=
  ![ex3x2PanelDZ₁ t, 11 / 20 - ex3x2PanelDZ₁ t]

/-- Definitional unfolding of `ex3x2PanelDZ`. -/
theorem ex3x2PanelDZ_def :
    ex3x2PanelDZ = fun t ↦ ![ex3x2PanelDZ₁ t, 11 / 20 - ex3x2PanelDZ₁ t] := by rfl

@[simp, grind =]
theorem ex3x2PanelDZ_apply (t : ℝ) (j : Fin 2) :
    ex3x2PanelDZ t j = (![ex3x2PanelDZ₁ t, 11 / 20 - ex3x2PanelDZ₁ t] : Fin 2 → ℝ) j := by rfl

/-- Smooth bounded positive trajectory `X(t) = (exp (f t), 1, exp (-t / 4 - 2 * f t))` driven by
`ex3x2PanelDZ` at `c₂ = -11 / 20`. -/
noncomputable def ex3x2PanelDX (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (ex3x2PanelDF t), 1, Real.exp (-t / 4 - 2 * ex3x2PanelDF t)]

/-- Definitional unfolding of `ex3x2PanelDX`. -/
theorem ex3x2PanelDX_def : ex3x2PanelDX =
    fun t ↦ ![Real.exp (ex3x2PanelDF t), 1, Real.exp (-t / 4 - 2 * ex3x2PanelDF t)] := by rfl

@[simp, grind =]
theorem ex3x2PanelDX_apply (t : ℝ) (i : Fin 3) :
    ex3x2PanelDX t i =
      (![Real.exp (ex3x2PanelDF t), 1,
        Real.exp (-t / 4 - 2 * ex3x2PanelDF t)] : Fin 3 → ℝ) i := by rfl

private lemma hasDerivAt_ex3x2PanelDF {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt ex3x2PanelDF (1 / 10 - ex3x2PanelDZ₁ t) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
    simpa [one_div, Function.comp_def] using
      (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).add_const 1)
  have hθ : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (s + 1)) (1 / (2 * (t + 1))) t := by
    convert hlog.const_mul (1 / 2 : ℝ) using 1
    field_simp [ht1]
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.log (s + 1)))
      (-Real.sin ((1 / 2 : ℝ) * Real.log (t + 1)) * (1 / (2 * (t + 1)))) t :=
    (Real.hasDerivAt_cos _).comp t hθ
  have h1sub : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos ((1 / 2 : ℝ) * Real.log (s + 1)))
      (Real.sin ((1 / 2 : ℝ) * Real.log (t + 1)) * (1 / (2 * (t + 1)))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hcos using 1
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s / 16)) (-(1 / 16 : ℝ)) t :=
    ((hasDerivAt_id t).div_const 16).neg
  have hprod := hlin.fun_mul h1sub
  rw [ex3x2PanelDF_def]
  convert hprod using 1
  rw [ex3x2PanelDZ₁_apply]
  field_simp [ht1]
  ring

private lemma contDiffOn_ex3x2PanelDZ : ContDiffOn ℝ (⊤ : ℕ∞) ex3x2PanelDZ (Ici 0) := by
  have hadd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + 1) (Ici 0) :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.log (t + 1)) (Ici 0) := fun t ht ↦ by
    have ht1 : t + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ t := ht
      linarith
    exact ((Real.contDiffAt_log.mpr ht1).comp t
      ((contDiff_id.add contDiff_const).contDiffAt)).contDiffWithinAt
  have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t + 1)) (Ici 0) :=
    contDiffOn_const.mul hlog
  have hfrac : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t / (32 * (t + 1))) (Ici 0) :=
    contDiffOn_id.div (contDiffOn_const.mul hadd) fun t ht ↦ by
      have : (0 : ℝ) ≤ t := ht; linarith
  have hz1 : ContDiffOn ℝ (⊤ : ℕ∞) ex3x2PanelDZ₁ (Ici 0) := by
    rw [ex3x2PanelDZ₁_def]
    exact contDiffOn_const.sub ((contDiffOn_const.mul
      (contDiffOn_const.sub (Real.contDiff_cos.comp_contDiffOn hθ))).sub
      (hfrac.mul (Real.contDiff_sin.comp_contDiffOn hθ)))
  refine contDiffOn_pi.mpr <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa only [ex3x2PanelDZ_apply, Matrix.cons_val_zero] using hz1
  · simpa only [ex3x2PanelDZ_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using
      contDiffOn_const.sub hz1

/-- Smooth oscillating-resource non-convergence witness: at `c₂ = -11 / 20 > -3 / 5`,
`ex3x2PanelDZ` is smooth, strictly positive in `[11/160, 41/160] × [47/160, 77/160]`, and lies on
`∂ℋ₂`; `ex3x2PanelDX` is a bounded positive resource solution with bound `1`, constant
`x₂(t) = 1`, and `min (x₁(t), x₃(t)) ≤ exp (-t / 12)`, yet neither `x₁(t)` nor `x₃(t)` converges
to `0`. -/
theorem ex3x2_panelD_oscillating_witness :
    (-3 / 5 : ℝ) < -11 / 20 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ex3x2PanelDZ (Ici 0) ∧
      (∀ t ≥ 0, ex3x2PanelDZ t ∈ posOrthant 2) ∧
      (∀ t ≥ 0,
        (11 / 160 : ℝ) ≤ ex3x2PanelDZ t 0 ∧ ex3x2PanelDZ t 0 ≤ 41 / 160 ∧
        (47 / 160 : ℝ) ≤ ex3x2PanelDZ t 1 ∧ ex3x2PanelDZ t 1 ≤ 77 / 160) ∧
      (∀ t ≥ 0, ex3x2PanelDZ t ∈ frontier (ex3x2HalfPlane2 (-11 / 20))) ∧
      IsBoundedPosResourceSolution ex3x2S (ex3x2C (-11 / 20)) ex3x2PanelDZ ex3x2PanelDX 1 ∧
      (∀ t ≥ 0, min (ex3x2PanelDX t 0) (ex3x2PanelDX t 2) ≤ Real.exp (-t / 12)) ∧
      (∀ t ≥ 0, ex3x2PanelDX t 1 = 1) ∧
      (∀ n : ℕ, ex3x2PanelDX (Real.exp (4 * Real.pi * n) - 1) 0 = 1) ∧
      (∀ n : ℕ, ex3x2PanelDX (Real.exp (2 * Real.pi * (2 * n + 1)) - 1) 2 = 1) ∧
      ¬ Tendsto (fun t ↦ ex3x2PanelDX t 0) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ ex3x2PanelDX t 2) atTop (𝓝 0) := by
  have hbox : ∀ t ≥ 0,
      (11 / 160 : ℝ) ≤ ex3x2PanelDZ t 0 ∧ ex3x2PanelDZ t 0 ≤ 41 / 160 ∧
      (47 / 160 : ℝ) ≤ ex3x2PanelDZ t 1 ∧ ex3x2PanelDZ t 1 ≤ 77 / 160 := fun t ht ↦ by
    have hcos_lo := Real.neg_one_le_cos ((1 / 2 : ℝ) * Real.log (t + 1))
    have hcos_hi := Real.cos_le_one ((1 / 2 : ℝ) * Real.log (t + 1))
    have hsin_lo := Real.neg_one_le_sin ((1 / 2 : ℝ) * Real.log (t + 1))
    have hsin_hi := Real.sin_le_one ((1 / 2 : ℝ) * Real.log (t + 1))
    have ht1 : 0 < t + 1 := by linarith
    have hq0 : 0 ≤ t / (32 * (t + 1)) := div_nonneg ht (by positivity)
    have hq1 : t / (32 * (t + 1)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]; linarith
    have hsin_hi' : (t / (32 * (t + 1))) * Real.sin ((1 / 2 : ℝ) * Real.log (t + 1)) ≤ 1 / 32 :=
      (mul_le_mul_of_nonneg_left hsin_hi hq0).trans (by linarith)
    have hsin_lo' :
        -(1 / 32 : ℝ) ≤ (t / (32 * (t + 1))) * Real.sin ((1 / 2 : ℝ) * Real.log (t + 1)) :=
      (show -(1 / 32 : ℝ) ≤ (t / (32 * (t + 1))) * (-1) by linarith).trans
        (mul_le_mul_of_nonneg_left hsin_lo hq0)
    simp only [ex3x2PanelDZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ex3x2PanelDZ₁_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hZ_pos : ∀ t ≥ 0, ex3x2PanelDZ t ∈ posOrthant 2 := fun t ht ↦
    mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr
      ⟨by linarith [(hbox t ht).1], by linarith [(hbox t ht).2.2.1]⟩
  have hZ_front : ∀ t ≥ 0, ex3x2PanelDZ t ∈ frontier (ex3x2HalfPlane2 (-11 / 20)) := fun t _ ↦ by
    rw [ex3x2HalfPlane2_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show (-11 / 20 : ℝ) + 1 * ex3x2PanelDZ t 0 + 1 * ex3x2PanelDZ t 1 = 0 by
        simp [ex3x2PanelDZ_apply]; ring)
  have hf_bounds : ∀ t ≥ 0, -t / 8 ≤ ex3x2PanelDF t ∧ ex3x2PanelDF t ≤ 0 := fun t ht ↦ by
    have hcos_lo := Real.neg_one_le_cos ((1 / 2 : ℝ) * Real.log (t + 1))
    have hcos_hi := Real.cos_le_one ((1 / 2 : ℝ) * Real.log (t + 1))
    rw [ex3x2PanelDF_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  have hsol : IsBoundedPosResourceSolution ex3x2S (ex3x2C (-11 / 20))
      ex3x2PanelDZ ex3x2PanelDX 1 := by
    rw [isBoundedPosResourceSolution_iff, isPosResourceSolution_iff, isResourceSolutionOn_iff]
    refine ⟨⟨contDiffOn_ex3x2PanelDZ.continuousOn, fun t _ ↦ mem_posOrthant_iff.mpr <|
        forall_fin3 (Real.exp_pos _) (by simp [ex3x2PanelDX_apply]) (Real.exp_pos _),
      fun t ht ↦ ?_⟩, fun t ht ↦ forall_fin3
        (Real.exp_le_one_iff.mpr (hf_bounds t ht).2) (by simp [ex3x2PanelDX_apply])
        (Real.exp_le_one_iff.mpr (by linarith [(hf_bounds t ht).1]))⟩
    have hf' := hasDerivAt_ex3x2PanelDF ht
    refine hasDerivWithinAt_pi.mpr <| forall_fin3 ?_ ?_ ?_
    · have h0 : resourceVectorField ex3x2S (ex3x2C (-11 / 20)) (ex3x2PanelDZ t)
          (ex3x2PanelDX t) 0 = Real.exp (ex3x2PanelDF t) * (1 / 10 - ex3x2PanelDZ₁ t) := by
        simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          ex3x2S_apply, ex3x2C_apply, ex3x2PanelDZ_apply, ex3x2PanelDX_apply]; ring
      exact h0 ▸ ((Real.hasDerivAt_exp (ex3x2PanelDF t)).comp t hf').hasDerivWithinAt
    · have h1 : resourceVectorField ex3x2S (ex3x2C (-11 / 20)) (ex3x2PanelDZ t)
          (ex3x2PanelDX t) 1 = 0 := by
        simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          ex3x2S_apply, ex3x2C_apply, ex3x2PanelDZ_apply, ex3x2PanelDX_apply]; ring
      exact h1 ▸ hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
    · have h2 : resourceVectorField ex3x2S (ex3x2C (-11 / 20)) (ex3x2PanelDZ t)
          (ex3x2PanelDX t) 2 = Real.exp (-t / 4 - 2 * ex3x2PanelDF t) *
            (-(1 / 4) - 2 * (1 / 10 - ex3x2PanelDZ₁ t)) := by
        simp [resourceVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          ex3x2S_apply, ex3x2C_apply, ex3x2PanelDZ_apply, ex3x2PanelDX_apply]; ring
      have harg : HasDerivAt (fun s : ℝ ↦ -s / 4 - 2 * ex3x2PanelDF s)
          (-(1 / 4) - 2 * (1 / 10 - ex3x2PanelDZ₁ t)) t := by
        simpa [neg_div] using ((hasDerivAt_id t).neg.div_const 4).fun_sub (hf'.const_mul 2)
      exact h2 ▸ ((Real.hasDerivAt_exp _).comp t harg).hasDerivWithinAt
  have hmin : ∀ t ≥ 0, min (ex3x2PanelDX t 0) (ex3x2PanelDX t 2) ≤ Real.exp (-t / 12) := by
    intro t _
    by_cases hcase : ex3x2PanelDF t ≤ -t / 12
    · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr hcase)
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by linarith))
  have hpeak0 : ∀ n : ℕ, ex3x2PanelDX (Real.exp (4 * Real.pi * n) - 1) 0 = 1 := fun n ↦ by
    simp only [ex3x2PanelDX_apply, Matrix.cons_val_zero, ex3x2PanelDF_apply,
      sub_add_cancel, Real.log_exp]
    rw [show (1 / 2 : ℝ) * (4 * Real.pi * n) = (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi]
    norm_num
  have hpeak2 : ∀ n : ℕ, ex3x2PanelDX (Real.exp (2 * Real.pi * (2 * n + 1)) - 1) 2 = 1 := by
    intro n
    simp only [ex3x2PanelDX_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ex3x2PanelDF_apply, sub_add_cancel, Real.log_exp]
    rw [show (1 / 2 : ℝ) * (2 * Real.pi * (2 * n + 1)) = (n : ℝ) * (2 * Real.pi) + Real.pi by
        ring, Real.cos_nat_mul_two_pi_add_pi]
    rw [show -(Real.exp (2 * Real.pi * (2 * n + 1)) - 1) / 4 -
        2 * (-((Real.exp (2 * Real.pi * (2 * n + 1)) - 1) / 16) * (1 - -1)) = 0 by ring,
      Real.exp_zero]
  have hnt0 : ¬ Tendsto (fun t ↦ ex3x2PanelDX t 0) atTop (𝓝 0) :=
    not_tendsto_zero_of_unit_peaks
      ((Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)).atTop_add
        tendsto_const_nhds) hpeak0
  have hnt2 : ¬ Tendsto (fun t ↦ ex3x2PanelDX t 2) atTop (𝓝 0) :=
    not_tendsto_zero_of_unit_peaks (by
      have hlin : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (2 * (n : ℝ) + 1)) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ ↦ (4 * Real.pi) * (n : ℝ) + 2 * Real.pi) atTop atTop :=
          (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).atTop_add
            tendsto_const_nhds
        convert h1 using 1
        ext n; ring
      exact (Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds) hpeak2
  exact ⟨by norm_num, contDiffOn_ex3x2PanelDZ, hZ_pos, hbox, hZ_front, hsol, hmin,
    fun _ _ ↦ rfl, hpeak0, hpeak2, hnt0, hnt2⟩

/-- Closed intersection region `G = ℋ₁ ∩ ℋ₂ ∩ ℋ₃` where all three species have nonpositive
per-capita growth rates under constant resource level `Z`. -/
def ex3x2RegionG (c₂ : ℝ) : Set (Fin 2 → ℝ) :=
  ex3x2HalfPlane1 ∩ ex3x2HalfPlane2 c₂ ∩ ex3x2HalfPlane3

/-- Definitional unfolding of `ex3x2RegionG`. -/
theorem ex3x2RegionG_def (c₂ : ℝ) :
    ex3x2RegionG c₂ = ex3x2HalfPlane1 ∩ ex3x2HalfPlane2 c₂ ∩ ex3x2HalfPlane3 := by rfl

@[simp, grind =]
theorem mem_ex3x2RegionG_iff {c₂ : ℝ} {Z : Fin 2 → ℝ} :
    Z ∈ ex3x2RegionG c₂ ↔
      -1 + Z 0 + 2 * Z 1 ≤ 0 ∧ c₂ + Z 0 + Z 1 ≤ 0 ∧ -1 + 3 * Z 0 + Z 1 ≤ 0 := by
  simp [ex3x2RegionG_def, and_assoc]

/-- First persistence vertex `∂ℋ₁ ∩ ∂ℋ₂` for `-3 / 5 < c₂ < -1 / 2`. -/
def ex3x2PanelBVertex12 (c₂ : ℝ) : Fin 2 → ℝ := ![-1 - 2 * c₂, 1 + c₂]

/-- Definitional unfolding of `ex3x2PanelBVertex12`. -/
theorem ex3x2PanelBVertex12_def (c₂ : ℝ) :
    ex3x2PanelBVertex12 c₂ = ![-1 - 2 * c₂, 1 + c₂] := by rfl

@[simp, grind =]
theorem ex3x2PanelBVertex12_apply (c₂ : ℝ) (j : Fin 2) :
    ex3x2PanelBVertex12 c₂ j = (![-1 - 2 * c₂, 1 + c₂] : Fin 2 → ℝ) j := by rfl

/-- Second persistence vertex `∂ℋ₂ ∩ ∂ℋ₃` for `-3 / 5 < c₂ < -1 / 3`. -/
noncomputable def ex3x2PanelBVertex23 (c₂ : ℝ) : Fin 2 → ℝ := ![(1 + c₂) / 2, (-1 - 3 * c₂) / 2]

/-- Definitional unfolding of `ex3x2PanelBVertex23`. -/
theorem ex3x2PanelBVertex23_def (c₂ : ℝ) :
    ex3x2PanelBVertex23 c₂ = ![(1 + c₂) / 2, (-1 - 3 * c₂) / 2] := by rfl

@[simp, grind =]
theorem ex3x2PanelBVertex23_apply (c₂ : ℝ) (j : Fin 2) :
    ex3x2PanelBVertex23 c₂ j = (![(1 + c₂) / 2, (-1 - 3 * c₂) / 2] : Fin 2 → ℝ) j := by rfl

private lemma ex3x2_rate_vals (c₂ : ℝ) (Z₀ : Fin 2 → ℝ) :
    (ex3x2C c₂ 0 + (ex3x2S *ᵥ Z₀) 0 = -1 + Z₀ 0 + 2 * Z₀ 1) ∧
      (ex3x2C c₂ 1 + (ex3x2S *ᵥ Z₀) 1 = c₂ + Z₀ 0 + Z₀ 1) ∧
      (ex3x2C c₂ 2 + (ex3x2S *ᵥ Z₀) 2 = -1 + 3 * Z₀ 0 + Z₀ 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex3x2S_apply, ex3x2C_apply]; ring)

private lemma mem_interior_affineHalfPlane_iff {a b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    {Z : Fin 2 → ℝ} :
    Z ∈ interior {W : Fin 2 → ℝ | a + b * W 0 + c * W 1 ≤ 0} ↔ a + b * Z 0 + c * Z 1 < 0 := by
  constructor
  · intro hZ
    have hle : a + b * Z 0 + c * Z 1 ≤ 0 := interior_subset hZ
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    exact (mem_frontier_affineHalfPlane hbc heq).2 hZ
  · intro hlt
    have hopen : IsOpen {W : Fin 2 → ℝ | a + b * W 0 + c * W 1 < 0} :=
      isOpen_lt ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1))) continuous_const
    have hsub : {W : Fin 2 → ℝ | a + b * W 0 + c * W 1 < 0} ⊆
        {W : Fin 2 → ℝ | a + b * W 0 + c * W 1 ≤ 0} :=
      fun _ hW ↦ le_of_lt (show a + b * _ + c * _ < 0 from hW)
    exact interior_maximal hsub hopen hlt

private lemma ex3x2_constZ_exp_isPosSolution (c₂ : ℝ) (Z₀ : Fin 2 → ℝ) :
    IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀)
      (fun t i ↦ Real.exp ((ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) * t)) := by
  rw [isPosResourceSolution_iff, isResourceSolutionOn_iff]
  refine ⟨continuousOn_const, fun t _ ↦ mem_posOrthant_iff.mpr fun i ↦ Real.exp_pos _,
    fun t _ ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ (ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) * s)
      (ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) t := by
    simpa using (hasDerivAt_id t).const_mul (ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i)
  have hder := ((Real.hasDerivAt_exp _).comp t hlin).hasDerivWithinAt (s := Ici 0)
  simpa [Function.comp_def, resourceVectorField_apply, mul_comm] using hder

private lemma ex3x2_constZ_exp_isBoundedPosSolution {c₂ : ℝ} {Z₀ : Fin 2 → ℝ}
    (hG : Z₀ ∈ ex3x2RegionG c₂) :
    IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀)
      (fun t i ↦ Real.exp ((ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) * t)) 1 := by
  rw [isBoundedPosResourceSolution_iff]
  refine ⟨ex3x2_constZ_exp_isPosSolution c₂ Z₀, fun t ht i ↦ ?_⟩
  have hr := ex3x2_rate_vals c₂ Z₀
  have hG' := mem_ex3x2RegionG_iff.mp hG
  have hle : ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i ≤ 0 := by
    revert i
    exact forall_fin3 (hr.1 ▸ hG'.1) (hr.2.1 ▸ hG'.2.1) (hr.2.2 ▸ hG'.2.2)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hle ht)

private lemma ex3x2_constZ_coord_eq {c₂ : ℝ} {Z₀ : Fin 2 → ℝ} {X : ℝ → Fin 3 → ℝ}
    (hX : IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X) (i : Fin 3) :
    ∀ t ≥ 0, X t i = X 0 i * Real.exp ((ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) * t) := by
  have hnonneg : IsNonnegResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X := by
    rw [isNonnegResourceSolution_iff, isResourceSolutionOn_iff]
    have h := isResourceSolutionOn_iff.mp (isPosResourceSolution_iff.mp hX)
    exact ⟨h.1, fun t ht ↦ posOrthant_subset_nonnegOrthant 3 (h.2.1 t ht), h.2.2⟩
  intro t ht
  have h := coord_eq_mul_exp_integral_of_nonnegResourceSolution hnonneg i t ht
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h

private lemma tendsto_mul_exp_zero {c r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (r * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (0 - (-r) * t)) atTop (𝓝 0) :=
    tendsto_exp_sub_mul_atTop (neg_pos.mpr hr)
  have h2 : Tendsto (fun t : ℝ ↦ c * Real.exp (0 - (-r) * t)) atTop (𝓝 (c * 0)) :=
    h1.const_mul c
  rw [mul_zero] at h2
  convert h2 using 1
  ext t
  ring_nf

/-- Constant-resource characterization of `ex3x2RegionG c₂`:
1. A bounded positive resource solution at constant `Z₀` exists if and only if
   `Z₀ ∈ ex3x2RegionG c₂`.
2. If `Z₀ ∉ ex3x2RegionG c₂`, then every positive solution at constant `Z₀` has at least one
   coordinate diverging to `+∞`.
3. `Z₀ ∈ interior (ex3x2RegionG c₂)` if and only if all three half-plane inequalities are strict,
   in which case every positive solution at constant `Z₀` has all three species decaying
   exponentially to `0`. -/
theorem ex3x2_constantZ_regionG_characterization (c₂ : ℝ) (Z₀ : Fin 2 → ℝ) :
    (Z₀ ∈ ex3x2RegionG c₂ ↔
        ∃ (X : ℝ → Fin 3 → ℝ) (β : ℝ),
          IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X β) ∧
      (Z₀ ∉ ex3x2RegionG c₂ →
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X →
          ∃ i : Fin 3, Tendsto (fun t ↦ X t i) atTop atTop) ∧
      (Z₀ ∈ interior (ex3x2RegionG c₂) ↔
        -1 + Z₀ 0 + 2 * Z₀ 1 < 0 ∧ c₂ + Z₀ 0 + Z₀ 1 < 0 ∧ -1 + 3 * Z₀ 0 + Z₀ 1 < 0) ∧
      (Z₀ ∈ interior (ex3x2RegionG c₂) →
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X →
          ∀ i : Fin 3, Tendsto (fun t ↦ X t i) atTop (𝓝 0)) := by
  have hr := ex3x2_rate_vals c₂ Z₀
  have hnotG : Z₀ ∉ ex3x2RegionG c₂ →
      ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X →
        ∃ i : Fin 3, Tendsto (fun t ↦ X t i) atTop atTop := by
    intro hnot X hX
    have hex : ∃ i : Fin 3, 0 < ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i := by
      by_contra hno
      push Not at hno
      exact hnot (mem_ex3x2RegionG_iff.mpr
        ⟨hr.1 ▸ hno 0, hr.2.1 ▸ hno 1, hr.2.2 ▸ hno 2⟩)
    rcases hex with ⟨i, hi_pos⟩
    refine ⟨i, ?_⟩
    have hx0 : 0 < X 0 i := mem_posOrthant_iff.mp
      ((isResourceSolutionOn_iff.mp (isPosResourceSolution_iff.mp hX)).2.1 0 le_rfl) i
    have heq := ex3x2_constZ_coord_eq hX i
    have hexp : Tendsto (fun t : ℝ ↦ X 0 i * Real.exp ((ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i) * t))
        atTop atTop :=
      Tendsto.const_mul_atTop hx0
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hi_pos tendsto_id))
    exact hexp.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq t ht).symm)
  have hint_iff : Z₀ ∈ interior (ex3x2RegionG c₂) ↔
      -1 + Z₀ 0 + 2 * Z₀ 1 < 0 ∧ c₂ + Z₀ 0 + Z₀ 1 < 0 ∧ -1 + 3 * Z₀ 0 + Z₀ 1 < 0 := by
    rw [ex3x2RegionG_def, interior_inter, interior_inter]
    have h1 := mem_interior_affineHalfPlane_iff (a := -1) (b := 1) (c := 2) (Or.inl one_ne_zero)
      (Z := Z₀)
    have h2 := mem_interior_affineHalfPlane_iff (a := c₂) (b := 1) (c := 1) (Or.inl one_ne_zero)
      (Z := Z₀)
    have h3 := mem_interior_affineHalfPlane_iff (a := -1) (b := 3) (c := 1) (Or.inr one_ne_zero)
      (Z := Z₀)
    simp only [Set.mem_inter_iff, ex3x2HalfPlane1_def, ex3x2HalfPlane2_def, ex3x2HalfPlane3_def]
    simpa [one_mul, and_assoc] using and_congr h1 (and_congr h2 h3)
  refine ⟨⟨fun hG ↦ ⟨_, 1, ex3x2_constZ_exp_isBoundedPosSolution hG⟩, ?_⟩, hnotG, hint_iff, ?_⟩
  · rintro ⟨X, β, hX⟩
    by_contra hnot
    obtain ⟨i, htop⟩ := hnotG hnot X (isBoundedPosResourceSolution_iff.mp hX).1
    have hbd := (isBoundedPosResourceSolution_iff.mp hX).2
    obtain ⟨t, ht0, hgt⟩ :=
      ((Filter.eventually_ge_atTop (0 : ℝ)).and (htop.eventually_gt_atTop β)).exists
    exact not_le_of_gt hgt (hbd t ht0 i)
  · intro hZint X hX i
    have hlt := hint_iff.mp hZint
    have hri : ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i < 0 := by
      revert i
      exact forall_fin3 (hr.1 ▸ hlt.1) (hr.2.1 ▸ hlt.2.1) (hr.2.2 ▸ hlt.2.2)
    have heq := ex3x2_constZ_coord_eq hX i
    exact (tendsto_mul_exp_zero hri).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq t ht).symm)

/-- Intermediate super-bifurcation regime `-3 / 5 < c₂ < -1 / 2`: the two positive vertices
`V₁₂ = ex3x2PanelBVertex12 c₂` and `V₂₃ = ex3x2PanelBVertex23 c₂` both lie in
`ex3x2RegionG c₂ ∩ posOrthant 2` on `frontier (ex3x2HalfPlane2 c₂)`, give persistence of `(x₁, x₂)`
with `x₃ → 0` at `V₁₂` and of `(x₂, x₃)` with `x₁ → 0` at `V₂₃`, and are the unique constant
resource levels in `ex3x2RegionG c₂ ∩ posOrthant 2` where two species have zero growth rate. -/
theorem ex3x2_panelB_two_vertices {c₂ : ℝ} (hlo : -3 / 5 < c₂) (hhi : c₂ < -1 / 2) :
    let V₁₂ := ex3x2PanelBVertex12 c₂
    let V₂₃ := ex3x2PanelBVertex23 c₂
    (V₁₂ ∈ ex3x2RegionG c₂ ∧ V₁₂ ∈ posOrthant 2 ∧
        V₁₂ ∈ frontier ex3x2HalfPlane1 ∧ V₁₂ ∈ frontier (ex3x2HalfPlane2 c₂) ∧
        (∃ X : ℝ → Fin 3 → ℝ,
          IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ V₁₂) X 1) ∧
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ V₁₂) X →
          (∀ t ≥ 0, X t 0 = X 0 0 ∧ X t 1 = X 0 1 ∧
              X t 2 = X 0 2 * Real.exp ((-3 - 5 * c₂) * t)) ∧
            Tendsto (fun t ↦ X t 2) atTop (𝓝 0)) ∧
      (V₂₃ ∈ ex3x2RegionG c₂ ∧ V₂₃ ∈ posOrthant 2 ∧
        V₂₃ ∈ frontier (ex3x2HalfPlane2 c₂) ∧ V₂₃ ∈ frontier ex3x2HalfPlane3 ∧
        (∃ X : ℝ → Fin 3 → ℝ,
          IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ V₂₃) X 1) ∧
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ V₂₃) X →
          (∀ t ≥ 0, X t 1 = X 0 1 ∧ X t 2 = X 0 2 ∧
              X t 0 = X 0 0 * Real.exp (((-3 - 5 * c₂) / 2) * t)) ∧
            Tendsto (fun t ↦ X t 0) atTop (𝓝 0)) ∧
      ∀ Z₀ ∈ ex3x2RegionG c₂ ∩ posOrthant 2,
        (∃ i j : Fin 3, i ≠ j ∧
            ex3x2C c₂ i + (ex3x2S *ᵥ Z₀) i = 0 ∧ ex3x2C c₂ j + (ex3x2S *ᵥ Z₀) j = 0) →
          Z₀ = V₁₂ ∨ Z₀ = V₂₃ := by
  dsimp only
  set V₁₂ := ex3x2PanelBVertex12 c₂
  set V₂₃ := ex3x2PanelBVertex23 c₂
  have h12_0 : V₁₂ 0 = -1 - 2 * c₂ := rfl
  have h12_1 : V₁₂ 1 = 1 + c₂ := rfl
  have h23_0 : V₂₃ 0 = (1 + c₂) / 2 := rfl
  have h23_1 : V₂₃ 1 = (-1 - 3 * c₂) / 2 := rfl
  have h12_G : V₁₂ ∈ ex3x2RegionG c₂ := by
    rw [mem_ex3x2RegionG_iff, h12_0, h12_1]
    constructor <;> [linarith; constructor <;> linarith]
  have h12_pos : V₁₂ ∈ posOrthant 2 := mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by rw [h12_0]; linarith, by rw [h12_1]; linarith⟩
  have h12_f1 : V₁₂ ∈ frontier ex3x2HalfPlane1 := by
    rw [ex3x2HalfPlane1_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show (-1 : ℝ) + 1 * V₁₂ 0 + 2 * V₁₂ 1 = 0 by rw [h12_0, h12_1]; ring)
  have h12_f2 : V₁₂ ∈ frontier (ex3x2HalfPlane2 c₂) := by
    rw [ex3x2HalfPlane2_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show c₂ + 1 * V₁₂ 0 + 1 * V₁₂ 1 = 0 by rw [h12_0, h12_1]; ring)
  have h23_G : V₂₃ ∈ ex3x2RegionG c₂ := by
    rw [mem_ex3x2RegionG_iff, h23_0, h23_1]
    constructor <;> [linarith; constructor <;> linarith]
  have h23_pos : V₂₃ ∈ posOrthant 2 := mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by rw [h23_0]; linarith, by rw [h23_1]; linarith⟩
  have h23_f2 : V₂₃ ∈ frontier (ex3x2HalfPlane2 c₂) := by
    rw [ex3x2HalfPlane2_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show c₂ + 1 * V₂₃ 0 + 1 * V₂₃ 1 = 0 by rw [h23_0, h23_1]; ring)
  have h23_f3 : V₂₃ ∈ frontier ex3x2HalfPlane3 := by
    rw [ex3x2HalfPlane3_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inr one_ne_zero)
      (show (-1 : ℝ) + 3 * V₂₃ 0 + 1 * V₂₃ 1 = 0 by rw [h23_0, h23_1]; ring)
  refine ⟨⟨h12_G, h12_pos, h12_f1, h12_f2, ⟨_, ex3x2_constZ_exp_isBoundedPosSolution h12_G⟩,
      fun X hX ↦ ?_⟩,
    ⟨h23_G, h23_pos, h23_f2, h23_f3, ⟨_, ex3x2_constZ_exp_isBoundedPosSolution h23_G⟩,
      fun X hX ↦ ?_⟩, ?_⟩
  · have hr := ex3x2_rate_vals c₂ V₁₂
    have hr0 : ex3x2C c₂ 0 + (ex3x2S *ᵥ V₁₂) 0 = 0 := by rw [hr.1, h12_0, h12_1]; ring
    have hr1 : ex3x2C c₂ 1 + (ex3x2S *ᵥ V₁₂) 1 = 0 := by rw [hr.2.1, h12_0, h12_1]; ring
    have hr2 : ex3x2C c₂ 2 + (ex3x2S *ᵥ V₁₂) 2 = -3 - 5 * c₂ := by rw [hr.2.2, h12_0, h12_1]; ring
    have hform : ∀ t ≥ 0, X t 0 = X 0 0 ∧ X t 1 = X 0 1 ∧
        X t 2 = X 0 2 * Real.exp ((-3 - 5 * c₂) * t) := fun t ht ↦
      ⟨by have h := ex3x2_constZ_coord_eq hX 0 t ht; rw [hr0, zero_mul, Real.exp_zero, mul_one] at h
          exact h,
       by have h := ex3x2_constZ_coord_eq hX 1 t ht; rw [hr1, zero_mul, Real.exp_zero, mul_one] at h
          exact h,
       by have h := ex3x2_constZ_coord_eq hX 2 t ht; rw [hr2] at h; exact h⟩
    exact ⟨hform, (tendsto_mul_exp_zero (by linarith : -3 - 5 * c₂ < 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hform t ht).2.2.symm)⟩
  · have hr := ex3x2_rate_vals c₂ V₂₃
    have hr0 : ex3x2C c₂ 0 + (ex3x2S *ᵥ V₂₃) 0 = (-3 - 5 * c₂) / 2 := by
      rw [hr.1, h23_0, h23_1]; ring
    have hr1 : ex3x2C c₂ 1 + (ex3x2S *ᵥ V₂₃) 1 = 0 := by rw [hr.2.1, h23_0, h23_1]; ring
    have hr2 : ex3x2C c₂ 2 + (ex3x2S *ᵥ V₂₃) 2 = 0 := by rw [hr.2.2, h23_0, h23_1]; ring
    have hform : ∀ t ≥ 0, X t 1 = X 0 1 ∧ X t 2 = X 0 2 ∧
        X t 0 = X 0 0 * Real.exp (((-3 - 5 * c₂) / 2) * t) := fun t ht ↦
      ⟨by have h := ex3x2_constZ_coord_eq hX 1 t ht; rw [hr1, zero_mul, Real.exp_zero, mul_one] at h
          exact h,
       by have h := ex3x2_constZ_coord_eq hX 2 t ht; rw [hr2, zero_mul, Real.exp_zero, mul_one] at h
          exact h,
       by have h := ex3x2_constZ_coord_eq hX 0 t ht; rw [hr0] at h; exact h⟩
    exact ⟨hform, (tendsto_mul_exp_zero (by linarith : (-3 - 5 * c₂) / 2 < 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hform t ht).2.2.symm)⟩
  · rintro Z₀ ⟨hG, _⟩ ⟨i, j, hij, hi, hj⟩
    have hr := ex3x2_rate_vals c₂ Z₀
    have hG' := mem_ex3x2RegionG_iff.mp hG
    match i, j, hij, hi, hj with
    | 0, 0, hij, _, _ | 1, 1, hij, _, _ | 2, 2, hij, _, _ => exact absurd rfl hij
    | 0, 1, _, hi, hj =>
      left; rw [hr.1] at hi; rw [hr.2.1] at hj
      exact funext <| Fin.forall_fin_two.mpr ⟨by rw [h12_0]; linarith, by rw [h12_1]; linarith⟩
    | 1, 0, _, hi, hj =>
      left; rw [hr.2.1] at hi; rw [hr.1] at hj
      exact funext <| Fin.forall_fin_two.mpr ⟨by rw [h12_0]; linarith, by rw [h12_1]; linarith⟩
    | 0, 2, _, hi, hj => rw [hr.1] at hi; rw [hr.2.2] at hj; linarith
    | 2, 0, _, hi, hj => rw [hr.2.2] at hi; rw [hr.1] at hj; linarith
    | 1, 2, _, hi, hj =>
      right; rw [hr.2.1] at hi; rw [hr.2.2] at hj
      exact funext <| Fin.forall_fin_two.mpr ⟨by rw [h23_0]; linarith, by rw [h23_1]; linarith⟩
    | 2, 1, _, hi, hj =>
      right; rw [hr.2.2] at hi; rw [hr.2.1] at hj
      exact funext <| Fin.forall_fin_two.mpr ⟨by rw [h23_0]; linarith, by rw [h23_1]; linarith⟩

/-- High super-bifurcation regime `-1 / 3 < c₂ < 0`: for every constant resource level
`Z₀ ∈ ex3x2RegionG c₂ ∩ posOrthant 2`, both `x₁` and `x₃` have strictly negative growth rates and
die out exponentially to `0` (and if `Z₀ ∉ frontier (ex3x2HalfPlane2 c₂)`, `x₂` dies out as well);
meanwhile at `Z₀ = ![-c₂ / 2, -c₂ / 2]` in `ex3x2RegionG c₂ ∩ posOrthant 2 ∩ frontier (ℋ₂)`,
there is a bounded positive solution where only `x₂` persists (`X t 1 = 1`) while `x₁, x₃ → 0`. -/
theorem ex3x2_panelC_only_x2_persists {c₂ : ℝ} (hlo : -1 / 3 < c₂) (hhi : c₂ < 0) :
    (∀ Z₀ ∈ ex3x2RegionG c₂ ∩ posOrthant 2,
      -1 + Z₀ 0 + 2 * Z₀ 1 < 0 ∧ -1 + 3 * Z₀ 0 + Z₀ 1 < 0 ∧
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X →
          Tendsto (fun t ↦ X t 0) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ X t 2) atTop (𝓝 0) ∧
            (Z₀ ∉ frontier (ex3x2HalfPlane2 c₂) → Tendsto (fun t ↦ X t 1) atTop (𝓝 0))) ∧
      let Z₀ : Fin 2 → ℝ := ![-c₂ / 2, -c₂ / 2]
      Z₀ ∈ ex3x2RegionG c₂ ∧ Z₀ ∈ posOrthant 2 ∧ Z₀ ∈ frontier (ex3x2HalfPlane2 c₂) ∧
        ∃ X : ℝ → Fin 3 → ℝ,
          IsBoundedPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X 1 ∧
            (∀ t ≥ 0, X t 1 = 1) ∧
            Tendsto (fun t ↦ X t 0) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ X t 2) atTop (𝓝 0) := by
  have hall : ∀ Z₀ ∈ ex3x2RegionG c₂ ∩ posOrthant 2,
      -1 + Z₀ 0 + 2 * Z₀ 1 < 0 ∧ -1 + 3 * Z₀ 0 + Z₀ 1 < 0 ∧
        ∀ X : ℝ → Fin 3 → ℝ, IsPosResourceSolution ex3x2S (ex3x2C c₂) (fun _ ↦ Z₀) X →
          Tendsto (fun t ↦ X t 0) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ X t 2) atTop (𝓝 0) ∧
            (Z₀ ∉ frontier (ex3x2HalfPlane2 c₂) → Tendsto (fun t ↦ X t 1) atTop (𝓝 0)) := by
    rintro Z₀ ⟨hG, hpos⟩
    have hG' := mem_ex3x2RegionG_iff.mp hG
    have hz0 : 0 < Z₀ 0 := mem_posOrthant_iff.mp hpos 0
    have hz1 : 0 < Z₀ 1 := mem_posOrthant_iff.mp hpos 1
    have hlt0 : -1 + Z₀ 0 + 2 * Z₀ 1 < 0 := by linarith
    have hlt2 : -1 + 3 * Z₀ 0 + Z₀ 1 < 0 := by linarith
    have hr := ex3x2_rate_vals c₂ Z₀
    refine ⟨hlt0, hlt2, fun X hX ↦ ⟨?_, ?_, fun hnf ↦ ?_⟩⟩
    · exact (tendsto_mul_exp_zero (hr.1 ▸ hlt0)).congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (ex3x2_constZ_coord_eq hX 0 t ht).symm)
    · exact (tendsto_mul_exp_zero (hr.2.2 ▸ hlt2)).congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (ex3x2_constZ_coord_eq hX 2 t ht).symm)
    · have hlt1 : c₂ + Z₀ 0 + Z₀ 1 < 0 := by
        refine lt_of_le_of_ne hG'.2.1 fun heq ↦ hnf ?_
        rw [ex3x2HalfPlane2_def]
        simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
          (show c₂ + 1 * Z₀ 0 + 1 * Z₀ 1 = 0 by linarith)
      exact (tendsto_mul_exp_zero (hr.2.1 ▸ hlt1)).congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (ex3x2_constZ_coord_eq hX 1 t ht).symm)
  refine ⟨hall, ?_⟩
  dsimp only
  let Z₀ : Fin 2 → ℝ := ![-c₂ / 2, -c₂ / 2]
  have hz0 : Z₀ 0 = -c₂ / 2 := rfl
  have hz1 : Z₀ 1 = -c₂ / 2 := rfl
  have hZ_G : Z₀ ∈ ex3x2RegionG c₂ := by
    rw [mem_ex3x2RegionG_iff, hz0, hz1]
    constructor <;> [linarith; constructor <;> linarith]
  have hZ_pos : Z₀ ∈ posOrthant 2 := mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by rw [hz0]; linarith, by rw [hz1]; linarith⟩
  have hZ_f2 : Z₀ ∈ frontier (ex3x2HalfPlane2 c₂) := by
    rw [ex3x2HalfPlane2_def]
    simpa [one_mul] using mem_frontier_affineHalfPlane (Or.inl one_ne_zero)
      (show c₂ + 1 * Z₀ 0 + 1 * Z₀ 1 = 0 by rw [hz0, hz1]; ring)
  have hbdd := ex3x2_constZ_exp_isBoundedPosSolution hZ_G
  have hlim := (hall Z₀ ⟨hZ_G, hZ_pos⟩).2.2 _ (isBoundedPosResourceSolution_iff.mp hbdd).1
  have hr1 : ex3x2C c₂ 1 + (ex3x2S *ᵥ Z₀) 1 = 0 := by
    rw [(ex3x2_rate_vals c₂ Z₀).2.1, hz0, hz1]; ring
  refine ⟨hZ_G, hZ_pos, hZ_f2, _, hbdd, fun t _ ↦ by rw [hr1, zero_mul, Real.exp_zero],
    hlim.1, hlim.2.1⟩

end Ex3x2

end Papers.arxiv_2203_01432
