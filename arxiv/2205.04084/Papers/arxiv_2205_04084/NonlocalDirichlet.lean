module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import Papers.arxiv_2205_04084.BoundaryBehavior
public import Papers.arxiv_2205_04084.Definition

import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nonlocal and Regional Fractional Dirichlet Problems (Surprise 3)

Formalization of Section 3, Surprise 3 (`\eqref{dirchlet_prob}`, `\eqref{dirchlet_prob1}`, and the
regional fractional Laplacian `(-Δ)_Ω^s`, lines 177–199) of Debajyoti Choudhuri,
*A quick sneak-peek at the $s$-fractional Laplacian operator* (`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.regionalFracLaplacianRawPV`,
  `Papers.arxiv_2205_04084.regionalFracLaplacianPV`,
  `Papers.arxiv_2205_04084.exteriorFracIntegral`,
  `Papers.arxiv_2205_04084.integrableOn_exterior_sub_div_norm`,
  `Papers.arxiv_2205_04084.tendsto_regionalFracLaplacianRawPV`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior`:
  domain/exterior splitting into `(-Δ)_Ω^s` and the exterior integral on `Ωᶜ`, plus exact
  normalization discrepancy witnesses on `sqrtBall1D`.
* `Papers.arxiv_2205_04084.regionalFracLaplacianPV_congr`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_sub_eq_of_eqOn`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_ne_of_eqOn_of_lt_exterior`,
  `Papers.arxiv_2205_04084.localDirichletNullMode`,
  `Papers.arxiv_2205_04084.exists_two_solutions_local_dirichlet_halfLaplacian`:
  exterior sensitivity and concrete PDE non-uniqueness on `(-1, 1)` with data on `{-1, 1}`.
* `Papers.arxiv_2205_04084.eq_of_fracLaplacianPV_eq_of_eqOn_compl`,
  `Papers.arxiv_2205_04084.existsUnique_weak_exterior_dirichlet`,
  `Papers.arxiv_2205_04084.eqOn_closure_of_regionalFracLaplacianPV_eq_of_eqOn_frontier`:
  classical maximum-principle uniqueness and variational `H^s` existence/uniqueness for the
  exterior Dirichlet problem, and classical uniqueness on `closure Ω` for the regional problem.

## Source correspondence

* `notes_on_fractional_Laplacian.tex` (Section 3, Surprise 3):
  - `\label{dirchlet_prob}` (lines 177–188): `tendsto_regionalFracLaplacianRawPV`,
    `fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior`, `fracLaplacianPV_sub_eq_of_eqOn`,
    `fracLaplacianPV_ne_of_eqOn_of_lt_exterior`,
    `exists_two_solutions_local_dirichlet_halfLaplacian`.
  - `\label{dirchlet_prob1}` (lines 189–194): `eq_of_fracLaplacianPV_eq_of_eqOn_compl`,
    `existsUnique_weak_exterior_dirichlet`.
  - Regional formulation (lines 196–199): `regionalFracLaplacianPV`,
    `regionalFracLaplacianPV_congr`, `eqOn_closure_of_regionalFracLaplacianPV_eq_of_eqOn_frontier`.

## Formalization Notes

* Line 186 and line 197 omit the normalization constant `C_{N, s}` (corresponding to
  `c_{N, 2s} = MeasureTheory.fractionalKernelConst N (2 * s)`): at `N = 1, s = 1 / 2` on
  `sqrtBall1D` at `x = 0` and `Ω = (-1, 1)`, the unnormalized quantities evaluate to `π` and `π - 2`
  rather than `1` and `1 - 2 / π`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section RegionalSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unnormalized principal-value regional fractional Laplacian on `Ω`:
`lim_{ε → 0⁺} ∫_{y ∈ Ω \ B_ε(x)} (u(x) - u(y)) / ‖x - y‖^{dim E + 2s}`. -/
def regionalFracLaplacianRawPV (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ∫ y in Ω \ Metric.ball x ε, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

theorem regionalFracLaplacianRawPV_def (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) :
    regionalFracLaplacianRawPV Ω s u x = Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
      ∫ y in Ω \ Metric.ball x ε, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
  rfl

@[simp] theorem regionalFracLaplacianRawPV_const (Ω : Set E) (s c : ℝ) (x : E) :
    regionalFracLaplacianRawPV Ω s (fun _ ↦ c) x = 0 := by
  rw [regionalFracLaplacianRawPV_def, show (fun ε : ℝ ↦ ∫ y in Ω \ Metric.ball x ε,
      (c - c) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) = fun _ ↦ (0 : ℝ) from by
    ext ε; simp]
  exact tendsto_const_nhds.limUnder_eq

@[simp] theorem regionalFracLaplacianRawPV_zero (Ω : Set E) (s : ℝ) (x : E) :
    regionalFracLaplacianRawPV Ω s (0 : E → ℝ) x = 0 :=
  regionalFracLaplacianRawPV_const Ω s 0 x

@[simp] theorem regionalFracLaplacianRawPV_add_const (Ω : Set E) (s : ℝ) (u : E → ℝ)
    (c : ℝ) (x : E) :
    regionalFracLaplacianRawPV Ω s (fun y ↦ u y + c) x = regionalFracLaplacianRawPV Ω s u x := by
  rw [regionalFracLaplacianRawPV_def, regionalFracLaplacianRawPV_def]
  congr 1; ext ε; congr 1; ext y; ring

/-- Normalized principal-value regional fractional Laplacian
`(-Δ)_Ω^s u(x) = c_{dim E, 2s} * regionalFracLaplacianRawPV Ω s u x`. -/
def regionalFracLaplacianPV (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
    regionalFracLaplacianRawPV Ω s u x

theorem regionalFracLaplacianPV_def (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) :
    regionalFracLaplacianPV Ω s u x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        regionalFracLaplacianRawPV Ω s u x := rfl

@[simp] theorem regionalFracLaplacianPV_const (Ω : Set E) (s c : ℝ) (x : E) :
    regionalFracLaplacianPV Ω s (fun _ ↦ c) x = 0 := by simp [regionalFracLaplacianPV_def]

@[simp] theorem regionalFracLaplacianPV_zero (Ω : Set E) (s : ℝ) (x : E) :
    regionalFracLaplacianPV Ω s (0 : E → ℝ) x = 0 := by simp [regionalFracLaplacianPV_def]

@[simp] theorem regionalFracLaplacianPV_add_const (Ω : Set E) (s : ℝ) (u : E → ℝ) (c : ℝ)
    (x : E) :
    regionalFracLaplacianPV Ω s (fun y ↦ u y + c) x = regionalFracLaplacianPV Ω s u x := by
  simp [regionalFracLaplacianPV_def]

/-- Normalized exterior fractional integral on `Ωᶜ`:
`c_{dim E, 2s} * ∫_{y ∈ Ωᶜ} (u(x) - u(y)) / ‖x - y‖^{dim E + 2s}`. -/
def exteriorFracIntegral (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
    ∫ y in Ωᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

theorem exteriorFracIntegral_def (Ω : Set E) (s : ℝ) (u : E → ℝ) (x : E) :
    exteriorFracIntegral Ω s u x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        ∫ y in Ωᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := rfl

@[simp] theorem exteriorFracIntegral_const (Ω : Set E) (s c : ℝ) (x : E) :
    exteriorFracIntegral Ω s (fun _ ↦ c) x = 0 := by simp [exteriorFracIntegral_def]

@[simp] theorem exteriorFracIntegral_zero (Ω : Set E) (s : ℝ) (x : E) :
    exteriorFracIntegral Ω s (0 : E → ℝ) x = 0 := by simp [exteriorFracIntegral_def]

@[simp] theorem exteriorFracIntegral_add_const (Ω : Set E) (s : ℝ) (u : E → ℝ) (c : ℝ) (x : E) :
    exteriorFracIntegral Ω s (fun y ↦ u y + c) x = exteriorFracIntegral Ω s u x := by
  rw [exteriorFracIntegral_def, exteriorFracIntegral_def]; congr 2; ext y; ring

/-- Exterior integrability of the first-difference kernel on `Ωᶜ` when `Ω` is open, `x ∈ Ω`,
`0 < s`, and `u` is bounded and a.e. strongly measurable. -/
theorem integrableOn_exterior_sub_div_norm [Nontrivial E] {s M : ℝ} (hs₀ : 0 < s)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∀ y, |u y| ≤ M) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y : E ↦
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) Ωᶜ volume := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact (integrableOn_sub_div_norm_compl_ball hs₀ hu_meas hu_bdd x hδ).mono_set
    (compl_subset_compl.mpr hball)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_second_diff_bound_of_contDiffAt {u : E → ℝ} {x : E}
    (hu_diff : ContDiffAt ℝ 2 u x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨f', ⟨u₁, hu₁, hf'⟩, hu_f'⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hu_diff
  obtain ⟨f'', u₂, hu₂, hf''_cont, hf''⟩ := contDiffAt_one_iff.mp hu_f'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu₁ hu₂)
  set δ : ℝ := r / 2
  have hδ : 0 < δ := by positivity
  have hcb : Metric.closedBall x δ ⊆ u₁ ∩ u₂ :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (hf''_cont.mono (hcb.trans inter_subset_right))
  have hK_nn : 0 ≤ K := (norm_nonneg (f'' x)).trans (hK x (Metric.mem_closedBall_self hδ.le))
  refine ⟨2 * K, δ, hδ, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (f' (x + t • h) - f' (x - t • h)) h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • h ∈ Metric.closedBall x δ ∧ x - t • h ∈ Metric.closedBall x δ := fun t ht ↦ by
    have hsm : ‖t • h‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hsm,
      by simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hsm⟩
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hu1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (f' (x + t • h) h) t :=
      (hf' _ (hcb (hmem t ht).1).1).comp_hasDerivAt t h1
    have hu2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(f' (x - t • h) h)) t := by
      simpa [Function.comp_def] using (hf' _ (hcb (hmem t ht).2).1).comp_hasDerivAt t h2
    exact ((hu1.add hu2).sub_const (2 * u x)).congr_deriv (by simp [g', sub_eq_add_neg])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * K * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmv := (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hf'' y (hcb hy).2).hasFDerivWithinAt)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hK y hy) (hmem t ht).2 (hmem t ht).1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      rw [show (x + t • h) - (x - t • h) = (2 * t) • h by module,
        norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖f' (x + t • h) - f' (x - t • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (K * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (K * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * K * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 = u (x + h) + u (x - h) - 2 * u x by simp [g],
    show g 0 = 0 from by simp [g]; ring, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

private lemma tendsto_regionalFracLaplacianRawPV_sub [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    {x : E} (hx : x ∈ Ω) (hu_diff : ContDiffAt ℝ 2 u x) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ω \ Metric.ball x ε,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (fracLaplacianRawPV s u x -
        ∫ y in Ωᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := by
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  have hc_pos : 0 < c :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  have hraw : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (c⁻¹ * TauCeti.RealFracSobolev.fracLaplacianPointwise s u x)) :=
    ((tendsto_fracLaplacianPV_eq_fracLaplacianPointwise hs₀ hs₁ hu_meas hu_bdd
      (exists_second_diff_bound_of_contDiffAt hu_diff)).const_mul c⁻¹).congr fun ε ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [← hraw.limUnder_eq] at hraw
  set f : E → ℝ := fun y ↦ (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  refine (hraw.sub_const (∫ y in Ωᶜ, f y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε0 hεδ
  have hsub : Metric.ball x ε ⊆ Ω := (Metric.ball_subset_ball hεδ.le).trans hball
  have hint_c := integrableOn_sub_div_norm_compl_ball hs₀ hu_meas hu_bdd x hε0
  have hset : (Metric.ball x ε)ᶜ = (Ω \ Metric.ball x ε) ∪ Ωᶜ := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun hy ↦ by_cases (fun h ↦ Or.inl ⟨h, hy⟩) Or.inr,
      fun h hb ↦ h.elim (fun h1 ↦ h1.2 hb) (fun h2 ↦ h2 (hsub hb))⟩
  have hsplit : ∫ y in (Metric.ball x ε)ᶜ, f y =
      (∫ y in Ω \ Metric.ball x ε, f y) + ∫ y in Ωᶜ, f y :=
    hset ▸ setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1)
      hΩ.isClosed_compl.measurableSet (hint_c.mono_set fun _ hy ↦ hy.2)
      (hint_c.mono_set (compl_subset_compl.mpr hsub))
  change (∫ y in (Metric.ball x ε)ᶜ, f y) - ∫ y in Ωᶜ, f y = ∫ y in Ω \ Metric.ball x ε, f y
  linarith

/-- Exact formula for `regionalFracLaplacianRawPV` as `fracLaplacianRawPV` minus the exterior
kernel integral when `Ω` is open, `x ∈ Ω`, `0 < s < 1`, and `u` is bounded measurable and `C²`
at `x`. -/
theorem regionalFracLaplacianRawPV_eq_fracLaplacianRawPV_sub [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    {x : E} (hx : x ∈ Ω) (hu_diff : ContDiffAt ℝ 2 u x) :
    regionalFracLaplacianRawPV Ω s u x = fracLaplacianRawPV s u x -
      ∫ y in Ωᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
  (tendsto_regionalFracLaplacianRawPV_sub hs₀ hs₁ hΩ hu_meas hu_bdd hx hu_diff).limUnder_eq

/-- Convergence of the truncated regional principal-value integral on `Ω \ B_ε(x)` to
`regionalFracLaplacianRawPV Ω s u x` as `ε → 0⁺`. -/
theorem tendsto_regionalFracLaplacianRawPV [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    {x : E} (hx : x ∈ Ω) (hu_diff : ContDiffAt ℝ 2 u x) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ω \ Metric.ball x ε,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (regionalFracLaplacianRawPV Ω s u x)) := by
  rw [regionalFracLaplacianRawPV_eq_fracLaplacianRawPV_sub hs₀ hs₁ hΩ hu_meas hu_bdd hx hu_diff]
  exact tendsto_regionalFracLaplacianRawPV_sub hs₀ hs₁ hΩ hu_meas hu_bdd hx hu_diff

/-- Domain/exterior splitting of `fracLaplacianPV`:
`fracLaplacianPV s u x = regionalFracLaplacianPV Ω s u x + exteriorFracIntegral Ω s u x`. -/
theorem fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    {x : E} (hx : x ∈ Ω) (hu_diff : ContDiffAt ℝ 2 u x) :
    fracLaplacianPV s u x = regionalFracLaplacianPV Ω s u x + exteriorFracIntegral Ω s u x := by
  rw [fracLaplacianPV_def, regionalFracLaplacianPV_def, exteriorFracIntegral_def,
    regionalFracLaplacianRawPV_eq_fracLaplacianRawPV_sub hs₀ hs₁ hΩ hu_meas hu_bdd hx hu_diff]
  ring

private lemma contDiffAt_sqrtBall1D {z : ℝ} (hz : |z| < 1) : ContDiffAt ℝ 2 sqrtBall1D z := by
  have hev : (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) =ᶠ[𝓝 z] sqrtBall1D :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (abs_lt.mp hz))
      fun y hy ↦ (sqrtBall1D_of_abs_lt (abs_lt.mpr hy)).symm
  exact ((ContDiff.contDiffAt (by fun_prop : ContDiff ℝ 2 (fun y : ℝ ↦ 1 - y ^ 2))).sqrt
    (by nlinarith [abs_lt.mp hz])).congr_of_eventuallyEq hev.symm

private lemma integral_exterior_sqrtBall1D_zero :
    (∫ y in (Set.Ioo (-1 : ℝ) 1)ᶜ, (sqrtBall1D 0 - sqrtBall1D y) /
      ‖0 - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2))) = 2 := by
  rw [show (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ) = 2 by rw [Module.finrank_self ℝ]; norm_num,
    sqrtBall1D_zero]
  have hrew : ∀ y ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ, (1 - sqrtBall1D y) / ‖0 - y‖ ^ (2 : ℝ) = (y ^ 2)⁻¹ := by
    intro y hy; simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hy
    rw [sqrtBall1D_of_one_le_abs ((le_or_gt y (-1)).elim (fun h ↦ le_trans (by linarith)
        (neg_le_abs y)) fun h ↦ le_trans (hy h) (le_abs_self y)),
      sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]
  have hset_ae : (Set.Ioo (-1 : ℝ) 1)ᶜ =ᵐ[volume] (Set.Iio (-1 : ℝ) ∪ Set.Ioi 1) := by
    filter_upwards [Iio_ae_eq_Iic (μ := volume) (a := (-1 : ℝ)),
      Ioi_ae_eq_Ici (μ := volume) (a := (1 : ℝ))] with y hy1 hy2
    simp only [mem_compl_iff, mem_Ioo, mem_union, not_and_or, not_lt]
    rw [← mem_Iic, ← hy1, ← mem_Ici, ← hy2]
  have hp : ∀ y ∈ Set.Ioi (1 : ℝ), (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := fun y hy ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hy).le,
      Real.rpow_natCast]
  have hint_pos : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun y hy ↦ (hp y hy).symm) measurableSet_Ioi
  have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
    ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hint_neg : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Set.Iio (-1)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (1 : ℝ)) (f := fun y : ℝ ↦ (y ^ 2)⁻¹)
    rw [hpre] at hmp; exact (hmp.mpr hint_pos).congr_fun (fun y _ ↦ by simp) measurableSet_Iio
  have hval_pos : ∫ y in Set.Ioi (1 : ℝ), (y ^ 2)⁻¹ = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hp,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]; norm_num
  have hval_neg : ∫ y in Set.Iio (-1 : ℝ), (y ^ 2)⁻¹ = 1 := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ ↦ (y ^ 2)⁻¹) (Set.Ioi 1)
    rw [hpre] at hmp
    rw [show (∫ y in Set.Iio (-1 : ℝ), (y ^ 2)⁻¹) = ∫ y in Set.Iio (-1 : ℝ), ((-y) ^ 2)⁻¹ from
      setIntegral_congr_fun measurableSet_Iio fun y _ ↦ by simp, hmp, hval_pos]
  have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [setIntegral_congr_fun isOpen_Ioo.isClosed_compl.measurableSet hrew,
    setIntegral_congr_set hset_ae,
    setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hval_neg, hval_pos]
  norm_num

/-- Normalization discrepancy witness for the full-space PV formula: at `N = 1, s = 1 / 2`,
`fracLaplacianRawPV (1 / 2) sqrtBall1D 0 = π` whereas `fracLaplacianPV (1 / 2) sqrtBall1D 0 = 1`.
-/
theorem fracLaplacianRawPV_ne_fracLaplacianPV_sqrtBall1D :
    fracLaplacianRawPV (1 / 2) sqrtBall1D 0 = Real.pi ∧
      fracLaplacianPV (1 / 2) sqrtBall1D 0 = 1 ∧
      fracLaplacianRawPV (1 / 2) sqrtBall1D 0 ≠ fracLaplacianPV (1 / 2) sqrtBall1D 0 := by
  have h1 := fracLaplacianPV_sqrtBall1D_eq_one (x := 0) (by norm_num)
  have hraw : fracLaplacianRawPV (1 / 2) sqrtBall1D 0 = Real.pi := by
    have h := h1
    rw [fracLaplacianPV_def, Module.finrank_self ℝ, fractionalKernelConst_one_one] at h
    field_simp [Real.pi_ne_zero] at h; exact h
  refine ⟨hraw, h1, ?_⟩
  rw [hraw, h1]; exact ne_of_gt (lt_trans (by norm_num) Real.pi_gt_three)

/-- Normalization discrepancy witness for the regional PV formula: on `Ω = (-1, 1)` at
`x = 0, s = 1 / 2`, `regionalFracLaplacianRawPV Ω (1 / 2) sqrtBall1D 0 = π - 2` whereas
`regionalFracLaplacianPV Ω (1 / 2) sqrtBall1D 0 = 1 - 2 / π`. -/
theorem regionalFracLaplacianRawPV_ne_regionalFracLaplacianPV_sqrtBall1D :
    regionalFracLaplacianRawPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 = Real.pi - 2 ∧
      regionalFracLaplacianPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 = 1 - 2 / Real.pi ∧
      regionalFracLaplacianRawPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 ≠
        regionalFracLaplacianPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 := by
  have hsplit := fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior (E := ℝ) (s := 1 / 2)
    (M := 1) (Ω := Set.Ioo (-1 : ℝ) 1) (u := sqrtBall1D) (x := 0) (by norm_num) (by norm_num)
    isOpen_Ioo continuous_sqrtBall1D.aestronglyMeasurable
    (fun y ↦ by rw [abs_of_nonneg (sqrtBall1D_nonneg y)]; exact sqrtBall1D_le_one y)
    (by norm_num) (contDiffAt_sqrtBall1D (by norm_num))
  have hext : exteriorFracIntegral (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 = 2 / Real.pi := by
    have hint := integral_exterior_sqrtBall1D_zero
    rw [Module.finrank_self ℝ] at hint
    rw [exteriorFracIntegral_def, Module.finrank_self ℝ, fractionalKernelConst_one_one, hint,
      inv_mul_eq_div]
  have hreg : regionalFracLaplacianPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 =
      1 - 2 / Real.pi := by
    rw [fracLaplacianPV_sqrtBall1D_eq_one (by norm_num), hext] at hsplit; linarith
  have hraw : regionalFracLaplacianRawPV (Set.Ioo (-1 : ℝ) 1) (1 / 2) sqrtBall1D 0 =
      Real.pi - 2 := by
    have h := hreg
    rw [regionalFracLaplacianPV_def, Module.finrank_self ℝ, fractionalKernelConst_one_one] at h
    field_simp [Real.pi_ne_zero] at h ⊢; linarith
  refine ⟨hraw, hreg, ?_⟩
  rw [hraw, hreg]; intro h; have := Real.pi_gt_three
  field_simp [Real.pi_ne_zero] at h; nlinarith

end RegionalSplitting

section IllPosedLocalDirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Congruence of `regionalFracLaplacianPV` on `Ω`: if `u₁` and `u₂` agree on a measurable set
`Ω` and `x ∈ Ω`, then `regionalFracLaplacianPV Ω s u₁ x = regionalFracLaplacianPV Ω s u₂ x`. -/
theorem regionalFracLaplacianPV_congr {Ω : Set E} (hΩ : MeasurableSet Ω) (s : ℝ)
    {u₁ u₂ : E → ℝ} (heq : EqOn u₁ u₂ Ω) {x : E} (hx : x ∈ Ω) :
    regionalFracLaplacianPV Ω s u₁ x = regionalFracLaplacianPV Ω s u₂ x := by
  rw [regionalFracLaplacianPV_def, regionalFracLaplacianPV_def,
    regionalFracLaplacianRawPV_def, regionalFracLaplacianRawPV_def]
  congr 2; ext ε
  exact setIntegral_congr_fun (hΩ.diff isOpen_ball.measurableSet)
    fun y hy ↦ by rw [heq hx, heq hy.1]

/-- Exterior difference formula: if `u₁` and `u₂` agree on an open set `Ω` (`x ∈ Ω`), are bounded
measurable, and are `C²` at `x`, then
`(-Δ)^s u₁(x) - (-Δ)^s u₂(x) = c_{N, 2s} ∫_{Ωᶜ} (u₂(y) - u₁(y)) / ‖x - y‖^{N + 2s}`. -/
theorem fracLaplacianPV_sub_eq_of_eqOn [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u₁ u₂ : E → ℝ} (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    {x : E} (hx : x ∈ Ω) (hu₁_diff : ContDiffAt ℝ 2 u₁ x) (hu₂_diff : ContDiffAt ℝ 2 u₂ x)
    (heq : EqOn u₁ u₂ Ω) :
    fracLaplacianPV s u₁ x - fracLaplacianPV s u₂ x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        ∫ y in Ωᶜ, (u₂ y - u₁ y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  rw [fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior
      hs₀ hs₁ hΩ hu₁_meas hu₁_bdd hx hu₁_diff,
    fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior
      hs₀ hs₁ hΩ hu₂_meas hu₂_bdd hx hu₂_diff,
    regionalFracLaplacianPV_congr hΩ.measurableSet s heq hx,
    exteriorFracIntegral_def, exteriorFracIntegral_def, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub (integrableOn_exterior_sub_div_norm hs₀ hΩ hu₁_meas hu₁_bdd hx)
      (integrableOn_exterior_sub_div_norm hs₀ hΩ hu₂_meas hu₂_bdd hx)]
  congr 1
  exact setIntegral_congr_fun hΩ.isClosed_compl.measurableSet fun y _ ↦ by
    change (u₁ x - u₁ y) / _ - (u₂ x - u₂ y) / _ = _; rw [heq hx]; ring

/-- Strict exterior sensitivity (ill-posedness of the local-boundary Dirichlet problem): if
`u₁ = u₂` on `Ω`, `u₁ ≤ u₂` on `Ωᶜ`, and `u₁ < u₂` on a nonempty open subset `U ⊆ Ωᶜ`, then
`fracLaplacianPV s u₁ x ≠ fracLaplacianPV s u₂ x`. -/
theorem fracLaplacianPV_ne_of_eqOn_of_lt_exterior [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u₁ u₂ : E → ℝ} (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    {x : E} (hx : x ∈ Ω) (hu₁_diff : ContDiffAt ℝ 2 u₁ x) (hu₂_diff : ContDiffAt ℝ 2 u₂ x)
    (heq : EqOn u₁ u₂ Ω) (hle : ∀ y ∈ Ωᶜ, u₁ y ≤ u₂ y)
    {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ωᶜ)
    (hU_lt : ∀ y ∈ U, u₁ y < u₂ y) :
    fracLaplacianPV s u₁ x ≠ fracLaplacianPV s u₂ x := by
  rw [← sub_ne_zero, fracLaplacianPV_sub_eq_of_eqOn hs₀ hs₁ hΩ hu₁_meas hu₁_bdd hu₂_meas hu₂_bdd
    hx hu₁_diff hu₂_diff heq]
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set f : E → ℝ := fun y ↦ (u₂ y - u₁ y) / ‖x - y‖ ^ α
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  have hint : IntegrableOn f Ωᶜ volume :=
    ((integrableOn_exterior_sub_div_norm hs₀ hΩ hu₁_meas hu₁_bdd hx).sub
      (integrableOn_exterior_sub_div_norm hs₀ hΩ hu₂_meas hu₂_bdd hx)).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply, f]; rw [heq hx]; ring)
      hΩ.isClosed_compl.measurableSet
  have hnn : 0 ≤ᵐ[volume.restrict Ωᶜ] f := ae_restrict_of_forall_mem hΩ.isClosed_compl.measurableSet
    fun y hy ↦ div_nonneg (sub_nonneg.mpr (hle y hy)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_pos : 0 < ∫ y in Ωᶜ, f y := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq0 ↦ ?_
    have hae0 : ∀ᵐ y ∂volume, y ∈ Ωᶜ → f y = 0 :=
      (ae_restrict_iff' hΩ.isClosed_compl.measurableSet).mp
        ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq0.symm)
    obtain ⟨y₀, hy₀⟩ := hU_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀
    have hsub_null : Metric.ball y₀ r ⊆ {y : E | ¬ (y ∈ Ωᶜ → f y = 0)} := fun y hy himp ↦
      (div_pos (sub_pos.mpr (hU_lt y (hball hy))) (Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h : x = y ↦ hU_sub (hball hy) (h ▸ hx))) α)).ne'
        (himp (hU_sub (hball hy)))
    exact (measure_ball_pos volume y₀ hr).ne' (measure_mono_null hsub_null (ae_iff.mp hae0))
  exact (mul_pos hc_pos hint_pos).ne'

/-- Explicit nonzero bounded continuous solution on `(-1, 1)` to `(-Δ)^{1/2} u = 0` in `(-1, 1)`
with homogeneous local boundary value `u = 0` on `∂(-1, 1) = {-1, 1}`:
`u(x) = 2 * sqrtBall1D (x / 2) - sqrtBall1D x - √3`. -/
def localDirichletNullMode (x : ℝ) : ℝ :=
  2 * sqrtBall1D (x / 2) - sqrtBall1D x - Real.sqrt 3

theorem localDirichletNullMode_def (x : ℝ) :
    localDirichletNullMode x = 2 * sqrtBall1D (x / 2) - sqrtBall1D x - Real.sqrt 3 := rfl

theorem continuous_localDirichletNullMode : Continuous localDirichletNullMode := by
  rw [show localDirichletNullMode = _ from funext localDirichletNullMode_def]
  exact ((continuous_const.mul (continuous_sqrtBall1D.comp (continuous_id.div_const 2))).sub
    continuous_sqrtBall1D).sub continuous_const

theorem abs_localDirichletNullMode_le (x : ℝ) : |localDirichletNullMode x| ≤ 3 + Real.sqrt 3 := by
  rw [localDirichletNullMode_def]
  have h1 : |sqrtBall1D (x / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sqrtBall1D_nonneg _)]; exact sqrtBall1D_le_one _
  have h2 : |sqrtBall1D x| ≤ 1 := by
    rw [abs_of_nonneg (sqrtBall1D_nonneg _)]; exact sqrtBall1D_le_one _
  have ht1 := abs_sub (2 * sqrtBall1D (x / 2) - sqrtBall1D x) (Real.sqrt 3)
  have ht2 := abs_sub (2 * sqrtBall1D (x / 2)) (sqrtBall1D x)
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at ht2
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at ht1; linarith

theorem localDirichletNullMode_eq_zero_of_mem_frontier {x : ℝ}
    (hx : x ∈ frontier (Set.Ioo (-1 : ℝ) 1)) : localDirichletNullMode x = 0 := by
  have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq zero_le_two]
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
  rcases hx with rfl | rfl
  · rw [localDirichletNullMode_def, sqrtBall1D_of_abs_lt (x := -1 / 2) (by norm_num),
      sqrtBall1D_of_one_le_abs (x := -1) (by norm_num), neg_div, neg_sq, hsq]; ring
  · rw [localDirichletNullMode_def, sqrtBall1D_of_abs_lt (x := 1 / 2) (by norm_num),
      sqrtBall1D_of_one_le_abs (x := 1) (by norm_num), hsq]; ring

theorem localDirichletNullMode_zero : localDirichletNullMode 0 = 1 - Real.sqrt 3 := by
  rw [localDirichletNullMode_def, zero_div, sqrtBall1D_zero]; ring

theorem localDirichletNullMode_zero_ne_zero : localDirichletNullMode 0 ≠ 0 := by
  rw [localDirichletNullMode_zero]; intro h
  have := congrArg (· ^ 2) (show Real.sqrt 3 = 1 by linarith)
  rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this

private lemma integrable_secondDiffKernel1D_sqrtBall1D_div_two {x : ℝ} (hx : |x| < 1) :
    Integrable (secondDiffKernel1D (fun y ↦ sqrtBall1D (y / 2)) x) := by
  have hx2 : |x / 2| < 1 := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  refine (((integrable_secondDiffKernel1D_sqrtBall1D hx2).comp_mul_left'
    (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul (((2 : ℝ) ^ 2)⁻¹)).congr (.of_forall fun t ↦ ?_)
  exact (secondDiffKernel1D_rescale (by norm_num : (2 : ℝ) ≠ 0) sqrtBall1D x t).symm

private lemma fracLaplacian1D_half_eq (u : ℝ → ℝ) (x : ℝ) :
    fracLaplacian1D (1 / 2) u x =
      -(fracLaplacianConst1D (1 / 2) / 2) * ∫ h : ℝ, secondDiffKernel1D u x h := by
  rw [fracLaplacian1D_def]
  have hint : (∫ h : ℝ, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * (1 / 2 : ℝ))) =
      -∫ h : ℝ, secondDiffKernel1D u x h := by
    rw [← integral_neg]; refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only
    rw [show (1 + 2 * (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      secondDiffKernel1D_def]; ring
  rw [hint]; ring

/-- `fracLaplacian1D (1 / 2)` vanishes on `localDirichletNullMode` everywhere in `(-1, 1)`. -/
theorem fracLaplacian1D_localDirichletNullMode_eq_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    fracLaplacian1D (1 / 2) localDirichletNullMode x = 0 := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hx2_abs : |x / 2| < 1 := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hk1 := integrable_secondDiffKernel1D_sqrtBall1D hx_abs
  have hk2 := integrable_secondDiffKernel1D_sqrtBall1D_div_two hx_abs
  have hf_f := fracLaplacian1D_sqrtBall1D_eq_one hx_abs
  have hf_g : fracLaplacian1D (1 / 2) (fun y ↦ sqrtBall1D (y / 2)) x = 1 / 2 := by
    have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hk2
    rw [halfLaplacian1D_rescale (by norm_num : (0 : ℝ) < 2) sqrtBall1D x,
      halfLaplacian1D_sqrtBall1D_eq hx2_abs] at hbridge
    field_simp [Real.pi_ne_zero] at hbridge ⊢; linarith
  rw [fracLaplacian1D_half_eq] at hf_f hf_g ⊢
  rw [show secondDiffKernel1D localDirichletNullMode x = fun h : ℝ ↦
      2 * secondDiffKernel1D (fun y ↦ sqrtBall1D (y / 2)) x h -
        secondDiffKernel1D sqrtBall1D x h from funext fun h ↦ by
      simp only [secondDiffKernel1D_def, localDirichletNullMode_def]; ring,
    integral_sub (hk2.const_mul 2) hk1, integral_const_mul]
  linarith

/-- `fracLaplacianPV (1 / 2)` vanishes on `localDirichletNullMode` everywhere in `(-1, 1)`. -/
theorem fracLaplacianPV_localDirichletNullMode_eq_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    fracLaplacianPV (1 / 2) localDirichletNullMode x = 0 := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hx2_abs : |x / 2| < 1 := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hdiff : ContDiffAt ℝ 2 localDirichletNullMode x := by
    rw [show localDirichletNullMode = _ from funext localDirichletNullMode_def]
    exact ((contDiffAt_const.mul ((contDiffAt_sqrtBall1D hx2_abs).comp x
      (contDiffAt_id.div_const 2))).sub (contDiffAt_sqrtBall1D hx_abs)).sub contDiffAt_const
  rw [fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff (by norm_num) (by norm_num)
      continuous_localDirichletNullMode.aestronglyMeasurable abs_localDirichletNullMode_le hdiff,
    ← fracLaplacian1D_eq_fracLaplacianPointwise (by norm_num) (by norm_num),
    fracLaplacian1D_localDirichletNullMode_eq_zero hx]

/-- Concrete PDE non-uniqueness for the local-boundary Dirichlet problem: there exist two
continuous bounded functions `u₁, u₂ : ℝ → ℝ` vanishing on `∂(-1, 1) = {-1, 1}` and solving
`(-Δ)^{1/2} uᵢ = 0` on `(-1, 1)` (in both `fracLaplacian1D` and `fracLaplacianPV` senses), yet
`u₁ 0 ≠ u₂ 0`. -/
theorem exists_two_solutions_local_dirichlet_halfLaplacian :
    ∃ u₁ u₂ : ℝ → ℝ, Continuous u₁ ∧ Continuous u₂ ∧
      (∃ M₁ : ℝ, ∀ x : ℝ, |u₁ x| ≤ M₁) ∧ (∃ M₂ : ℝ, ∀ x : ℝ, |u₂ x| ≤ M₂) ∧
      (∀ x ∈ frontier (Set.Ioo (-1 : ℝ) 1), u₁ x = 0 ∧ u₂ x = 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        fracLaplacian1D (1 / 2) u₁ x = 0 ∧ fracLaplacianPV (1 / 2) u₁ x = 0 ∧
        fracLaplacian1D (1 / 2) u₂ x = 0 ∧ fracLaplacianPV (1 / 2) u₂ x = 0) ∧
      u₁ 0 ≠ u₂ 0 :=
  ⟨0, localDirichletNullMode, continuous_zero, continuous_localDirichletNullMode,
    ⟨0, fun _ ↦ by simp⟩, ⟨3 + Real.sqrt 3, abs_localDirichletNullMode_le⟩,
    fun _ hx ↦ ⟨rfl, localDirichletNullMode_eq_zero_of_mem_frontier hx⟩,
    fun x hx ↦ ⟨fracLaplacian1D_const (1 / 2) 0 x, fracLaplacianPV_zero (1 / 2) x,
      fracLaplacian1D_localDirichletNullMode_eq_zero hx,
      fracLaplacianPV_localDirichletNullMode_eq_zero hx⟩,
    localDirichletNullMode_zero_ne_zero.symm⟩

end IllPosedLocalDirichlet

section WellPosedDirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_unit_vec [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sub_ball_bounds {x₀ y₀ y : E} {r : ℝ}
    (hr : r ≤ ‖x₀ - y₀‖ / 2) (hy : y ∈ Metric.ball y₀ r) :
    ‖x₀ - y₀‖ / 2 < ‖x₀ - y‖ ∧ ‖x₀ - y‖ ≤ 2 * ‖x₀ - y₀‖ := by
  have h1 : ‖y - y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have h2 := norm_sub_norm_le (x₀ - y₀) (y - y₀)
  rw [show (x₀ - y₀) - (y - y₀) = x₀ - y by abel] at h2
  have h3 : ‖x₀ - y‖ ≤ ‖x₀ - y₀‖ + ‖y - y₀‖ := by
    calc ‖x₀ - y‖ = ‖(x₀ - y₀) - (y - y₀)‖ := by abel_nf
      _ ≤ ‖x₀ - y₀‖ + ‖y - y₀‖ := norm_sub_le _ _
  exact ⟨by linarith, by linarith⟩

private lemma setIntegral_ball_lower_bound {S : Set E} (hS : MeasurableSet S)
    {f : E → ℝ} (hint : IntegrableOn f S volume) (hnn : ∀ y ∈ S, 0 ≤ f y)
    {y₀ : E} {r m : ℝ} (hsub : Metric.ball y₀ r ⊆ S) (hm : ∀ y ∈ Metric.ball y₀ r, m ≤ f y) :
    m * volume.real (Metric.ball y₀ r) ≤ ∫ y in S, f y :=
  calc m * volume.real (Metric.ball y₀ r)
      = ∫ _ in Metric.ball y₀ r, m := by rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ y in Metric.ball y₀ r, f y := setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint.mono_set hsub) isOpen_ball.measurableSet hm
    _ ≤ ∫ y in S, f y := setIntegral_mono_set hint (ae_restrict_of_forall_mem hS hnn)
        hsub.eventuallySubset

private lemma fracLaplacianPV_sub [Nontrivial E] {s M₁ M₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u₁ u₂ : E → ℝ} (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    {x : E} (hu₁_diff : ContDiffAt ℝ 2 u₁ x) (hu₂_diff : ContDiffAt ℝ 2 u₂ x) :
    fracLaplacianPV s (fun y ↦ u₁ y - u₂ y) x =
      fracLaplacianPV s u₁ x - fracLaplacianPV s u₂ x := by
  have hw_meas : AEStronglyMeasurable (fun y ↦ u₁ y - u₂ y) volume := hu₁_meas.sub hu₂_meas
  have hw_bdd : ∀ y, |u₁ y - u₂ y| ≤ M₁ + M₂ := fun y ↦
    (abs_sub (u₁ y) (u₂ y)).trans (add_le_add (hu₁_bdd y) (hu₂_bdd y))
  rw [fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff hs₀ hs₁ hw_meas hw_bdd
      (hu₁_diff.sub hu₂_diff),
    fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff hs₀ hs₁ hu₁_meas hu₁_bdd hu₁_diff,
    fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff hs₀ hs₁ hu₂_meas hu₂_bdd hu₂_diff,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    show (fun h : E ↦ ((u₁ (x + h) - u₂ (x + h)) + (u₁ (x - h) - u₂ (x - h)) -
        2 * (u₁ x - u₂ x)) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun h : E ↦ (u₁ (x + h) + u₁ (x - h) - 2 * u₁ x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) -
        (u₂ (x + h) + u₂ (x - h) - 2 * u₂ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) from
      funext fun h ↦ by ring,
    integral_sub (integrable_second_diff_div_norm_rpow hs₀ hs₁ hu₁_meas hu₁_bdd
      (exists_second_diff_bound_of_contDiffAt hu₁_diff))
      (integrable_second_diff_div_norm_rpow hs₀ hs₁ hu₂_meas hu₂_bdd
      (exists_second_diff_bound_of_contDiffAt hu₂_diff))]
  ring

private lemma regionalFracLaplacianPV_nonneg_of_isMaxOn [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) {w : E → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) (hw_bdd : ∀ y, |w y| ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hw_diff : ContDiffAt ℝ 2 w x₀) (hmax : ∀ y ∈ Ω, w y ≤ w x₀) :
    0 ≤ regionalFracLaplacianPV Ω s w x₀ := by
  have hc_pos := MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
    (by linarith : 0 < 2 * s) (by linarith : 2 * s < 2)
  rw [regionalFracLaplacianPV_def]
  exact mul_nonneg hc_pos.le (ge_of_tendsto
    (tendsto_regionalFracLaplacianRawPV hs₀ hs₁ hΩ hw_meas hw_bdd hx₀ hw_diff)
    (.of_forall fun ε ↦ setIntegral_nonneg (hΩ.measurableSet.diff isOpen_ball.measurableSet)
      fun y hy ↦ div_nonneg (sub_nonneg.mpr (hmax y hy.1)) (Real.rpow_nonneg (norm_nonneg _) _)))

private lemma sub_le_zero_of_fracLaplacianPV_eq_of_eqOn_compl [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u₁ u₂ : E → ℝ}
    (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁_diff : ContDiffOn ℝ 2 u₁ Ω) (hu₂_diff : ContDiffOn ℝ 2 u₂ Ω)
    (hpde : ∀ x ∈ Ω, fracLaplacianPV s u₁ x = fracLaplacianPV s u₂ x) (hbdy : EqOn u₁ u₂ Ωᶜ) :
    ∀ x : E, u₁ x - u₂ x ≤ 0 := by
  classical
  let w : E → ℝ := fun x ↦ u₁ x - u₂ x
  have hw_ext : ∀ y ∈ Ωᶜ, w y = 0 := fun y hy ↦ sub_eq_zero.mpr (hbdy hy)
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, _, hmax⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn
      (hne.mono subset_closure) (hu₁_cont.sub hu₂_cont)
    by_cases hpos : 0 < w x₀
    · exfalso
      have hx₀ : x₀ ∈ Ω := by_contra fun h ↦ by linarith [hw_ext x₀ h]
      have hw_meas : AEStronglyMeasurable w volume := hu₁_meas.sub hu₂_meas
      have hw_bdd : ∀ y, |w y| ≤ M₁ + M₂ := fun y ↦
        (abs_sub (u₁ y) (u₂ y)).trans (add_le_add (hu₁_bdd y) (hu₂_bdd y))
      have hw_diff : ContDiffAt ℝ 2 w x₀ :=
        (hu₁_diff.contDiffAt (hΩ_open.mem_nhds hx₀)).sub
          (hu₂_diff.contDiffAt (hΩ_open.mem_nhds hx₀))
      have hreg_nn := regionalFracLaplacianPV_nonneg_of_isMaxOn hs₀ hs₁ hΩ_open hw_meas hw_bdd
        hx₀ hw_diff fun y hy ↦ hmax (subset_closure hy)
      obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
      obtain ⟨e, he⟩ := exists_unit_vec (E := E)
      set R : ℝ := max R₀ 1; set y₀ : E := (R + 2) • e
      have hball_sub : Metric.ball y₀ 1 ⊆ Ωᶜ := fun y hy hmem ↦ by
        have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have h2 : ‖y‖ < R := lt_of_lt_of_le
          (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hmem) (le_max_left R₀ 1)
        have h3 : ‖y₀‖ - ‖y‖ ≤ ‖y - y₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y₀ y
        have hy₀ : ‖y₀‖ = R + 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
        linarith
      set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
      set f : E → ℝ := fun y ↦ (w x₀ - w y) / ‖x₀ - y‖ ^ α
      set m : ℝ := w x₀ / (‖x₀‖ + ‖y₀‖ + 1) ^ α
      have hm_pos : 0 < m :=
        div_pos hpos (Real.rpow_pos_of_pos (by positivity : 0 < ‖x₀‖ + ‖y₀‖ + 1) α)
      have hint_pos : 0 < ∫ y in Ωᶜ, f y := lt_of_lt_of_le (mul_pos hm_pos
          (ENNReal.toReal_pos (measure_ball_pos volume y₀ zero_lt_one).ne' measure_ball_lt_top.ne))
        (setIntegral_ball_lower_bound (f := f) (m := m) hΩ_open.isClosed_compl.measurableSet
          (integrableOn_exterior_sub_div_norm hs₀ hΩ_open hw_meas hw_bdd hx₀)
          (fun y hy ↦ div_nonneg (by rw [hw_ext y hy, sub_zero]; exact hpos.le)
            (Real.rpow_nonneg (norm_nonneg _) _)) hball_sub fun y hy ↦ by
          have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hxy_le : ‖x₀ - y‖ ≤ ‖x₀‖ + ‖y₀‖ + 1 := by
            have := norm_sub_le x₀ y; have := norm_le_norm_sub_add y y₀; linarith
          have hxy_pos : 0 < ‖x₀ - y‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hball_sub hy (h ▸ hx₀))
          rw [show f y = w x₀ / ‖x₀ - y‖ ^ α by
            dsimp only [f]; rw [hw_ext y (hball_sub hy), sub_zero]]
          exact div_le_div_of_nonneg_left hpos.le (Real.rpow_pos_of_pos hxy_pos α)
            (Real.rpow_le_rpow hxy_pos.le hxy_le (by positivity)))
      have hext_pos : 0 < exteriorFracIntegral Ω s w x₀ := by
        rw [exteriorFracIntegral_def]
        exact mul_pos (MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
          (by linarith) (by linarith)) hint_pos
      have hsplit := fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior hs₀ hs₁ hΩ_open
        hw_meas hw_bdd hx₀ hw_diff
      have hpv0 : fracLaplacianPV s w x₀ = 0 := by
        rw [fracLaplacianPV_sub hs₀ hs₁ hu₁_meas hu₁_bdd hu₂_meas hu₂_bdd
          (hu₁_diff.contDiffAt (hΩ_open.mem_nhds hx₀))
          (hu₂_diff.contDiffAt (hΩ_open.mem_nhds hx₀)), hpde x₀ hx₀, sub_self]
      linarith
    · exact fun x ↦ if hx : x ∈ Ω then (hmax (subset_closure hx)).trans (not_lt.mp hpos)
        else (hw_ext x hx).le
  · have hcompl : Ωᶜ = univ := eq_univ_of_forall fun x hx ↦ hne ⟨x, hx⟩
    exact fun x ↦ (hw_ext x (hcompl ▸ mem_univ x)).le

/-- **Classical maximum-principle uniqueness for the exterior Dirichlet problem**: if `u₁, u₂`
are bounded measurable, continuous on `closure Ω`, `C²` on the bounded open set `Ω`, satisfy
`(-Δ)^s u₁ = (-Δ)^s u₂` on `Ω`, and `u₁ = u₂` on `Ωᶜ`, then `u₁ = u₂` everywhere on `E`. -/
theorem eq_of_fracLaplacianPV_eq_of_eqOn_compl [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u₁ u₂ : E → ℝ}
    (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁_diff : ContDiffOn ℝ 2 u₁ Ω) (hu₂_diff : ContDiffOn ℝ 2 u₂ Ω)
    (hpde : ∀ x ∈ Ω, fracLaplacianPV s u₁ x = fracLaplacianPV s u₂ x) (hbdy : EqOn u₁ u₂ Ωᶜ) :
    ∀ x : E, u₁ x = u₂ x := fun x ↦ le_antisymm
  (sub_nonpos.mp (sub_le_zero_of_fracLaplacianPV_eq_of_eqOn_compl hs₀ hs₁ hΩ_open hΩ_bdd
    hu₁_meas hu₁_bdd hu₂_meas hu₂_bdd hu₁_cont hu₂_cont hu₁_diff hu₂_diff hpde hbdy x))
  (sub_nonpos.mp (sub_le_zero_of_fracLaplacianPV_eq_of_eqOn_compl hs₀ hs₁ hΩ_open hΩ_bdd
    hu₂_meas hu₂_bdd hu₁_meas hu₁_bdd hu₂_cont hu₁_cont hu₂_diff hu₁_diff
    (fun y hy ↦ (hpde y hy).symm) hbdy.symm x))

/-- **Variational weak existence and uniqueness for the exterior Dirichlet problem**: for any
`[Nontrivial E]`, `0 < s < 1`, bounded set `Ω` (in particular any bounded open domain `Ω`), and
ambient `g : TauCeti.RealFracSobolev E s`, there exists a unique `u : TauCeti.RealFracSobolev E s`
matching `g` modulo `H̃^s(Ω)` (`u - g ∈ tildeSubmodule E s Ω`) and satisfying
`u.fracDirichletForm v = 0` for all `v ∈ tildeSubmodule E s Ω`. -/
theorem existsUnique_weak_exterior_dirichlet [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (g : PaperLib.RealFracSobolev E s) :
    ∃! u : PaperLib.RealFracSobolev E s,
      u - g ∈ PaperLib.FractionalSobolev.tildeSubmodule E s Ω ∧
      ∀ v ∈ PaperLib.FractionalSobolev.tildeSubmodule E s Ω, u.fracDirichletForm v = 0 := by
  have ha₀ := PaperLib.FractionalSobolev.isCoercive_zeroTraceForm_fracDirichletFormCLM
    (E := E) hs₀ hs₁ hΩ_bdd
  obtain ⟨u, ⟨htr, hform⟩, huniq⟩ := ha₀.existsUnique_harmonicLift
    (PaperLib.FractionalSobolev.exteriorTraceCLM_surjective (E := E) s Ω)
    (PaperLib.FractionalSobolev.exteriorTraceCLM E s Ω g)
  have hker : ∀ v : PaperLib.RealFracSobolev E s,
      v ∈ (PaperLib.FractionalSobolev.exteriorTraceCLM E s Ω).ker ↔
        v ∈ PaperLib.FractionalSobolev.tildeSubmodule E s Ω := fun v ↦ by
    rw [PaperLib.FractionalSobolev.ker_exteriorTraceCLM]
  refine ⟨u, ⟨(PaperLib.FractionalSobolev.exteriorTraceCLM_eq_iff).mp htr, fun v hv ↦ ?_⟩,
    fun w ⟨hw_mem, hw_form⟩ ↦ huniq w
      ⟨(PaperLib.FractionalSobolev.exteriorTraceCLM_eq_iff).mpr hw_mem, fun v hv ↦ ?_⟩⟩
  · simpa only [PaperLib.FractionalSobolev.fracDirichletFormCLM_apply] using
      hform v ((hker v).mpr hv)
  · simpa only [PaperLib.FractionalSobolev.fracDirichletFormCLM_apply] using
      hw_form v ((hker v).mp hv)

private lemma regionalFracLaplacianPV_sub [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u₁ u₂ : E → ℝ} (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    {x : E} (hx : x ∈ Ω) (hu₁_diff : ContDiffAt ℝ 2 u₁ x) (hu₂_diff : ContDiffAt ℝ 2 u₂ x) :
    regionalFracLaplacianPV Ω s (fun y ↦ u₁ y - u₂ y) x =
      regionalFracLaplacianPV Ω s u₁ x - regionalFracLaplacianPV Ω s u₂ x := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have ht_sub : Tendsto (fun ε : ℝ ↦ ∫ y in Ω \ Metric.ball x ε,
      ((u₁ x - u₂ x) - (u₁ y - u₂ y)) / ‖x - y‖ ^ α) (𝓝[>] 0)
      (𝓝 (regionalFracLaplacianRawPV Ω s u₁ x - regionalFracLaplacianRawPV Ω s u₂ x)) := by
    refine ((tendsto_regionalFracLaplacianRawPV hs₀ hs₁ hΩ hu₁_meas hu₁_bdd hx hu₁_diff).sub
      (tendsto_regionalFracLaplacianRawPV hs₀ hs₁ hΩ hu₂_meas hu₂_bdd hx hu₂_diff)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1_int := (integrableOn_sub_div_norm_compl_ball hs₀ hu₁_meas hu₁_bdd x hε).mono_set
      (show Ω \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ from fun _ hy ↦ hy.2)
    have h2_int := (integrableOn_sub_div_norm_compl_ball hs₀ hu₂_meas hu₂_bdd x hε).mono_set
      (show Ω \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ from fun _ hy ↦ hy.2)
    rw [← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun (hΩ.measurableSet.diff isOpen_ball.measurableSet) fun y _ ↦ by ring
  rw [regionalFracLaplacianPV_def, regionalFracLaplacianPV_def, regionalFracLaplacianPV_def,
    regionalFracLaplacianRawPV_def, ht_sub.limUnder_eq]; ring

private lemma sub_le_zero_of_regionalFracLaplacianPV_eq_of_eqOn_frontier [Nontrivial E]
    {s M₁ M₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u₁ u₂ : E → ℝ}
    (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁_diff : ContDiffOn ℝ 2 u₁ Ω) (hu₂_diff : ContDiffOn ℝ 2 u₂ Ω)
    (hpde : ∀ x ∈ Ω, regionalFracLaplacianPV Ω s u₁ x = regionalFracLaplacianPV Ω s u₂ x)
    (hbdy : EqOn u₁ u₂ (frontier Ω)) :
    ∀ x ∈ closure Ω, u₁ x - u₂ x ≤ 0 := by
  let w : E → ℝ := fun x ↦ u₁ x - u₂ x
  have hw_fr : ∀ z ∈ frontier Ω, w z = 0 := fun z hz ↦ sub_eq_zero.mpr (hbdy hz)
  by_cases hne : Ω.Nonempty
  · have hw_cont : ContinuousOn w (closure Ω) := hu₁_cont.sub hu₂_cont
    obtain ⟨x₀, hx₀_cl, hmax⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn
      (hne.mono subset_closure) hw_cont
    by_cases hpos : 0 < w x₀
    · exfalso
      have hx₀ : x₀ ∈ Ω := by_contra fun hnot ↦ by
        linarith [hw_fr x₀ (hΩ_open.frontier_eq.symm ▸ ⟨hx₀_cl, hnot⟩)]
      have hΩ_ne_univ : Ω ≠ univ := fun huniv ↦ by
        obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : E)
        obtain ⟨e, he⟩ := exists_unit_vec (E := E)
        have hm := hR (huniv ▸ mem_univ ((|R| + 1) • e))
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he,
          mul_one] at hm
        linarith [le_abs_self R]
      obtain ⟨z, hz_fr⟩ := nonempty_frontier_iff.mpr ⟨hne, hΩ_ne_univ⟩
      have hnot_const : ∃ y₀ ∈ Ω, w y₀ ≠ w x₀ := by
        by_contra hconst; push Not at hconst
        have hz_cl := frontier_subset_closure hz_fr
        have hnb := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
        linarith [tendsto_nhds_unique ((hw_cont z hz_cl).mono_left (nhdsWithin_mono z
          subset_closure)) (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
          fun _ hy ↦ (hconst _ hy).symm)), hw_fr z hz_fr]
      obtain ⟨y₀, hy₀, hy₀_ne⟩ := hnot_const
      have hy₀_lt : w y₀ < w x₀ := lt_of_le_of_ne (hmax (subset_closure hy₀)) hy₀_ne
      have hxy_pos : 0 < ‖x₀ - y₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by subst h; exact hy₀_lt.ne rfl)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp ((hw_cont.continuousAt (mem_nhds_iff.mpr
        ⟨Ω, subset_closure, hΩ_open, hy₀⟩)).tendsto.eventually
        (Iio_mem_nhds (by linarith : w y₀ < (w y₀ + w x₀) / 2)))
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀
      set r : ℝ := min (min r₁ r₂) (‖x₀ - y₀‖ / 2)
      have hr_pos : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos hxy_pos)
      set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
      set f : E → ℝ := fun y ↦ (w x₀ - w y) / ‖x₀ - y‖ ^ α
      set m : ℝ := ((w x₀ - w y₀) / 2) / (2 * ‖x₀ - y₀‖) ^ α
      have hw_meas : AEStronglyMeasurable w volume := hu₁_meas.sub hu₂_meas
      have hw_bdd : ∀ y, |w y| ≤ M₁ + M₂ := fun y ↦
        (abs_sub (u₁ y) (u₂ y)).trans (add_le_add (hu₁_bdd y) (hu₂_bdd y))
      have hw_diff : ContDiffAt ℝ 2 w x₀ := (hu₁_diff.contDiffAt (hΩ_open.mem_nhds hx₀)).sub
        (hu₂_diff.contDiffAt (hΩ_open.mem_nhds hx₀))
      have hge_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          m * volume.real (Metric.ball y₀ r) ≤ ∫ y in Ω \ Metric.ball x₀ ε, f y := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr_pos)]
          with ε (hε0 : 0 < ε) (hεr : ε < r)
        have hsub_ball : Metric.ball y₀ r ⊆ Ω \ Metric.ball x₀ ε := fun y hy ↦ by
          have hnb := norm_sub_ball_bounds (x₀ := x₀) (min_le_right _ _) hy
          refine ⟨hball₂ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))
            hy), fun hbx ↦ ?_⟩
          have hdx : ‖y - x₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hbx
          have hr_half : r ≤ ‖x₀ - y₀‖ / 2 := min_le_right _ _
          rw [norm_sub_rev] at hdx; linarith [hnb.1]
        have hm_on : ∀ y ∈ Metric.ball y₀ r, m ≤ f y := fun y hy ↦ by
          have hy1 : w y < (w y₀ + w x₀) / 2 :=
            hball₁ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hy)
          have hnb := norm_sub_ball_bounds (x₀ := x₀) (min_le_right _ _) hy
          have hnorm_pos : 0 < ‖x₀ - y‖ := by linarith [hnb.1]
          calc m ≤ ((w x₀ - w y₀) / 2) / ‖x₀ - y‖ ^ α :=
                div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hnorm_pos α)
                  (Real.rpow_le_rpow hnorm_pos.le hnb.2 (by positivity))
            _ ≤ f y := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hnorm_pos.le α)
        exact setIntegral_ball_lower_bound (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)
          ((integrableOn_sub_div_norm_compl_ball hs₀ hw_meas hw_bdd x₀ hε0).mono_set
            fun _ h ↦ h.2)
          (fun y hy ↦ div_nonneg (sub_nonneg.mpr (hmax (subset_closure hy.1)))
            (Real.rpow_nonneg (norm_nonneg _) _))
          hsub_ball hm_on
      have hraw_pos : 0 < regionalFracLaplacianRawPV Ω s w x₀ := lt_of_lt_of_le (mul_pos
          (div_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) α))
          (ENNReal.toReal_pos (measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne))
        (ge_of_tendsto (tendsto_regionalFracLaplacianRawPV hs₀ hs₁ hΩ_open hw_meas hw_bdd hx₀
          hw_diff) hge_ev)
      have hpv_pos : 0 < regionalFracLaplacianPV Ω s w x₀ := by
        rw [regionalFracLaplacianPV_def]
        exact mul_pos (MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
          (by linarith) (by linarith)) hraw_pos
      have hpv0 : regionalFracLaplacianPV Ω s w x₀ = 0 := by
        rw [regionalFracLaplacianPV_sub hs₀ hs₁ hΩ_open hu₁_meas hu₁_bdd hu₂_meas hu₂_bdd hx₀
          (hu₁_diff.contDiffAt (hΩ_open.mem_nhds hx₀))
          (hu₂_diff.contDiffAt (hΩ_open.mem_nhds hx₀)), hpde x₀ hx₀, sub_self]
      linarith
    · exact fun x hx ↦ (hmax hx).trans (not_lt.mp hpos)
  · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty]; exact fun _ hx ↦ hx.elim

/-- **Classical uniqueness on `closure Ω` for the regional Dirichlet problem**: if `u₁, u₂` are
bounded measurable, continuous on `closure Ω`, `C²` on the bounded open set `Ω`, satisfy
`(-Δ)_Ω^s u₁ = (-Δ)_Ω^s u₂` on `Ω`, and `u₁ = u₂` on `∂Ω`, then `u₁ = u₂` on `closure Ω`. -/
theorem eqOn_closure_of_regionalFracLaplacianPV_eq_of_eqOn_frontier [Nontrivial E] {s M₁ M₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u₁ u₂ : E → ℝ}
    (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∀ y, |u₁ y| ≤ M₁)
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∀ y, |u₂ y| ≤ M₂)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁_diff : ContDiffOn ℝ 2 u₁ Ω) (hu₂_diff : ContDiffOn ℝ 2 u₂ Ω)
    (hpde : ∀ x ∈ Ω, regionalFracLaplacianPV Ω s u₁ x = regionalFracLaplacianPV Ω s u₂ x)
    (hbdy : EqOn u₁ u₂ (frontier Ω)) :
    EqOn u₁ u₂ (closure Ω) := fun x hx ↦ le_antisymm
  (sub_nonpos.mp (sub_le_zero_of_regionalFracLaplacianPV_eq_of_eqOn_frontier hs₀ hs₁ hΩ_open
    hΩ_bdd hu₁_meas hu₁_bdd hu₂_meas hu₂_bdd hu₁_cont hu₂_cont hu₁_diff hu₂_diff hpde hbdy x hx))
  (sub_nonpos.mp (sub_le_zero_of_regionalFracLaplacianPV_eq_of_eqOn_frontier hs₀ hs₁ hΩ_open
    hΩ_bdd hu₂_meas hu₂_bdd hu₁_meas hu₁_bdd hu₂_cont hu₁_cont hu₂_diff hu₁_diff
    (fun y hy ↦ (hpde y hy).symm) hbdy.symm x hx))

end WellPosedDirichlet

end Papers.arxiv_2205_04084
