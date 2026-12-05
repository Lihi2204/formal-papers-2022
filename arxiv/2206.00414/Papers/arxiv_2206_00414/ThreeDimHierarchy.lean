module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.EnergyTimeAverages

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Three-Dimensional `Q_{n,m}` Base Identities, Vorticity PDE, and Helical Counterexamples

This module formalizes the base `Q_{n,m}` reductions, the 3D vorticity evolution equation, and
the stationary helical counterexamples of Section 7.1 and Appendix C of `arXiv:2206.00414v2` for
smooth spatially `1`-periodic solutions of the dimensionless 3D incompressible Toner–Tu (ITT)
equations under standard Lean axioms. Steps 1–3 of the sharp `\mathcal{A}_0`-restored 3D
hierarchy repair are formalized in `ThreeDimLadder.lean` and `ThreeDimHigherLadder.lean`.

1. The base reductions `Q_{n,1} = H_n^{1/(2n-1)}` (`n \ge 1`), `Q_{0,m} = \|u\|_{2m}^{2m/(2m-3)}`,
   and the 3D vorticity evolution equation with vortex stretching `\omega \cdot \nabla u` and
   cubic curl damping `-\mathrm{Re}_\beta \nabla \times (|u|^2 u)`.
2. A genuine-carrier counterexample (`stationaryHelicalVelocity P 1`) showing that omitting
   `\mathcal{A}_0` in the `d = 3` bounds on `\langle Q_{2,1} \rangle_T`,
   `\langle Q_{0,m} \rangle_T` (`m > 2`), and `\langle \|u\|_\infty \rangle_T` fails by an
   arbitrarily large factor for all `T > 0` and in the `T \to \infty` limit, even with
   `P.Re_β < P.Re_ν`, `1 \le P.α₀ * P.Re_ν`, zero spatial mean, and `H_1 > 0`.

## Main declarations

* `Papers.arxiv_2206_00414.threeDimNormQ_one_eq_sobolevH_rpow`,
  `Papers.arxiv_2206_00414.threeDimNormQ_two_one`,
  `Papers.arxiv_2206_00414.threeDimNormQ_zero_eq`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.vorticity3D_evolution`.
* `Papers.arxiv_2206_00414.not_limsup_timeAvg_threeDim_bounds_without_activityParam`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:est3}` (`\label{Q1a}`–`\label{Q2c}`) and `\label{appB}`.
  * Steps 1–3 (`\label{f1a}`–`\label{f10}`, `\label{fgt1a}`–`\label{Qn3}`,
    `\label{um1}`–`\label{um6}`) are formalized in `ThreeDimLadder.lean` and
    `ThreeDimHigherLadder.lean`.

## Formalization Notes

* In Appendix C (`\label{f8}`–`\label{f10}`, propagated to `\label{Q1a}`), substituting `\langle
  Q_{1,1} \rangle_T = \langle H_1 \rangle_T` from
  `\label{ee3b}` omitted `\mathcal{A}_0` (writing `\alpha_0 \mathrm{Re}_\nu` instead of
  `\alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`), dropped one factor of `\mathrm{Re}_\nu` when
  passing from `\label{f7b}` to `\label{f8}` (giving `\mathrm{Re}_\nu^2` instead of
  `\mathrm{Re}_\nu^3`, so `\mathrm{Re}_\nu^{7/3}` became `\mathrm{Re}_\nu^2`), and dropped
  the positive negative-power terms `\alpha_0 \langle H_1^{-1} \rangle_T` and
  `\alpha_0 \langle H_n^{-1/(2n-1)} \rangle_T`. Stationary zero-mean 3D helical
  solutions `stationaryHelicalVelocity P 1` show that `\label{Q1a}`, and
  `\label{Q2c}` can fail by arbitrarily large factors without `\mathcal{A}_0`
  (`not_limsup_timeAvg_threeDim_bounds_without_activityParam`). The Steps 1–3 repairs with
  platform regularization and restored `\mathcal{A}_0` and `\mathrm{Re}_\nu^{7/3}` scaling are
  formalized in `ThreeDimLadder.lean` and `ThreeDimHigherLadder.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. `Q_{n,1}` Identity, `Q_{0,m}` Formula, and 3D Vorticity Evolution -/

/-- Scaling identity `Q_{n,1}(u) = H_n(u)^{1/(2n-1)}` for all `n \ge 1`. -/
theorem threeDimNormQ_one_eq_sobolevH_rpow {n : ℕ} (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ n 1 u = sobolevH n u ^ (1 / (2 * (n : ℝ) - 1)) := by
  have h2m : (2 : ℝ) * 1 = 2 := by norm_num
  have hsqrt : unitLpNorm 2 (iteratedGradHSNorm n u) = sobolevH n u ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (unitLpNorm_nonneg 2 (iteratedGradHSNorm n u)),
      unitLpNorm_two_iteratedGradHSNorm_sq, sobolevH_apply]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hexp : scalingExponent n 1 3 = 2 / (2 * (n : ℝ) - 1) := by
    rw [scalingExponent_three]
    congr 1
    ring
  rw [threeDimNormQ_apply, h2m, hsqrt, hexp, ← Real.rpow_mul (sobolevH_nonneg n u)]
  congr 1
  field_simp

/-- Specialization `Q_{2,1}(u) = H_2(u)^{1/3}`. -/
theorem threeDimNormQ_two_one (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ 2 1 u = sobolevH 2 u ^ (1 / 3 : ℝ) := by
  rw [threeDimNormQ_one_eq_sobolevH_rpow (n := 2) (by decide)]
  norm_num

/-- Explicit `L^{2m}` expression `Q_{0,m}(u) = \|u\|_{2m}^{2m/(2m-3)}`. -/
theorem threeDimNormQ_zero_eq (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ 0 m u = unitLpNorm (2 * m) u ^ (2 * m / (2 * m - 3)) := by
  have hlp : unitLpNorm (2 * m) (iteratedGradHSNorm 0 u) = unitLpNorm (2 * m) u := by
    rw [unitLpNorm_def, periodicLpNorm_def, unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ ?_
    simp [iteratedGradHSNorm_zero]
  rw [threeDimNormQ_apply, hlp, scalingExponent_three]
  congr 1
  push_cast
  ring

private lemma coordPartial_finSum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (j : Fin d) :
    coordPartial j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, coordPartial j (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordPartial_apply]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x := by
      simp_rw [← Finset.sum_apply]
      exact DifferentiableAt.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    change coordPartial j (fun y ↦ F a y + (fun z ↦ ∑ i ∈ s, F i z) y) x = _
    rw [coordPartial_add (hF a (Finset.mem_insert_self a s)) hsum_diff j,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma inner_euclidean_single_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro k _ hki
    simp [EuclideanSpace.single, hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma gradient_apply_coord {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
    ∇ q x i = coordPartial i q x := by
  rw [← inner_euclidean_single_one (∇ q x) i, inner_gradient_left, coordPartial_apply]

private lemma vorticity3D_add {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    vorticity3D (fun y ↦ f y + g y) x = vorticity3D f x + vorticity3D g x := by
  have hcomp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ f y i) x ∧
      DifferentiableAt ℝ (fun y ↦ g y i) x := fun i ↦
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hf,
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hg⟩
  ext i
  rw [PiLp.add_apply]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, vorticity3D_apply_zero, vorticity3D_apply_zero]
    change coordPartial 1 (fun y ↦ f y 2 + g y 2) x -
        coordPartial 2 (fun y ↦ f y 1 + g y 1) x = _
    rw [coordPartial_add (hcomp 2).1 (hcomp 2).2 1,
      coordPartial_add (hcomp 1).1 (hcomp 1).2 2]
    ring
  · rw [vorticity3D_apply_one, vorticity3D_apply_one, vorticity3D_apply_one]
    change coordPartial 2 (fun y ↦ f y 0 + g y 0) x -
        coordPartial 0 (fun y ↦ f y 2 + g y 2) x = _
    rw [coordPartial_add (hcomp 0).1 (hcomp 0).2 2,
      coordPartial_add (hcomp 2).1 (hcomp 2).2 0]
    ring
  · rw [vorticity3D_apply_two, vorticity3D_apply_two, vorticity3D_apply_two]
    change coordPartial 0 (fun y ↦ f y 1 + g y 1) x -
        coordPartial 1 (fun y ↦ f y 0 + g y 0) x = _
    rw [coordPartial_add (hcomp 1).1 (hcomp 1).2 0,
      coordPartial_add (hcomp 0).1 (hcomp 0).2 1]
    ring

private lemma vorticity3D_sub {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    vorticity3D (fun y ↦ f y - g y) x = vorticity3D f x - vorticity3D g x := by
  have hcomp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ f y i) x ∧
      DifferentiableAt ℝ (fun y ↦ g y i) x := fun i ↦
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hf,
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hg⟩
  ext i
  rw [PiLp.sub_apply]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, vorticity3D_apply_zero, vorticity3D_apply_zero]
    change coordPartial 1 (fun y ↦ f y 2 - g y 2) x -
        coordPartial 2 (fun y ↦ f y 1 - g y 1) x = _
    rw [coordPartial_sub (hcomp 2).1 (hcomp 2).2 1,
      coordPartial_sub (hcomp 1).1 (hcomp 1).2 2]
    ring
  · rw [vorticity3D_apply_one, vorticity3D_apply_one, vorticity3D_apply_one]
    change coordPartial 2 (fun y ↦ f y 0 - g y 0) x -
        coordPartial 0 (fun y ↦ f y 2 - g y 2) x = _
    rw [coordPartial_sub (hcomp 0).1 (hcomp 0).2 2,
      coordPartial_sub (hcomp 2).1 (hcomp 2).2 0]
    ring
  · rw [vorticity3D_apply_two, vorticity3D_apply_two, vorticity3D_apply_two]
    change coordPartial 0 (fun y ↦ f y 1 - g y 1) x -
        coordPartial 1 (fun y ↦ f y 0 - g y 0) x = _
    rw [coordPartial_sub (hcomp 1).1 (hcomp 1).2 0,
      coordPartial_sub (hcomp 0).1 (hcomp 0).2 1]
    ring

private lemma vorticity3D_const_smul (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D (fun y ↦ c • f y) x = c • vorticity3D f x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, vorticity3D_apply_zero]
    change coordPartial 1 (fun y ↦ c • f y 2) x - coordPartial 2 (fun y ↦ c • f y 1) x = _
    rw [coordPartial_const_smul, coordPartial_const_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [vorticity3D_apply_one, vorticity3D_apply_one]
    change coordPartial 2 (fun y ↦ c • f y 0) x - coordPartial 0 (fun y ↦ c • f y 2) x = _
    rw [coordPartial_const_smul, coordPartial_const_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [vorticity3D_apply_two, vorticity3D_apply_two]
    change coordPartial 0 (fun y ↦ c • f y 1) x - coordPartial 1 (fun y ↦ c • f y 0) x = _
    rw [coordPartial_const_smul, coordPartial_const_smul, smul_eq_mul, smul_eq_mul]
    ring

private lemma vorticity3D_gradient_eq_zero {q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hq : ContDiff ℝ 2 q) (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D (∇ q) x = 0 := by
  have hfun : ∀ i : Fin 3, (fun y ↦ ∇ q y i) = coordPartial i q :=
    fun i ↦ funext fun y ↦ gradient_apply_coord i
  ext i
  simp only [PiLp.zero_apply]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, hfun 2, hfun 1, coordPartial_comm hq 1 2 x, sub_self]
  · rw [vorticity3D_apply_one, hfun 0, hfun 2, coordPartial_comm hq 2 0 x, sub_self]
  · rw [vorticity3D_apply_two, hfun 1, hfun 0, coordPartial_comm hq 0 1 x, sub_self]

private lemma contDiff_laplacian_infty {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  have hfun : Δ f = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j f) x :=
    funext fun x ↦ laplacian_eq_sum_coordPartial (hf.of_le (by simp)) x
  rw [hfun]
  exact ContDiff.sum fun j _ ↦
    ((hf.coordPartial (m := (∞ : WithTop ℕ∞)) (by simp) j).coordPartial
      (m := (∞ : WithTop ℕ∞)) (by simp) j)

private lemma contDiff_directionalConvection_infty {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection u v) := by
  have hfun : TauCeti.PDE.directionalConvection u v = fun x ↦ fderiv ℝ v x (u x) :=
    funext fun x ↦ TauCeti.PDE.directionalConvection_apply u v x
  rw [hfun]
  exact (hv.fderiv_right (by simp)).clm_apply hu

private lemma contDiff_cubic_infty {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun y ↦ ‖u y‖ ^ 2 • u y) := by
  have hsq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (u y i) ^ 2 := funext fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcd_sq : ContDiff ℝ ∞ (fun y ↦ ‖u y‖ ^ 2) := by
    rw [hsq]
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu).pow 2
  exact hcd_sq.smul hu

private lemma contDiff_vorticity3D {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {m : WithTop ℕ∞} (hu : ContDiff ℝ (m + 1) u) :
    ContDiff ℝ m (vorticity3D u) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ (m + 1) (fun y ↦ u y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hfun : vorticity3D u = fun y ↦ WithLp.toLp 2 ![
      coordPartial 1 (fun z ↦ u z 2) y - coordPartial 2 (fun z ↦ u z 1) y,
      coordPartial 2 (fun z ↦ u z 0) y - coordPartial 0 (fun z ↦ u z 2) y,
      coordPartial 0 (fun z ↦ u z 1) y - coordPartial 1 (fun z ↦ u z 0) y] := by
    ext y i
    rcases fin_three_cases i with rfl | rfl | rfl
    · rw [vorticity3D_apply_zero]; rfl
    · rw [vorticity3D_apply_one]; rfl
    · rw [vorticity3D_apply_two]; rfl
  rw [hfun]
  have hpi : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ ![
      coordPartial 1 (fun z ↦ u z 2) y - coordPartial 2 (fun z ↦ u z 1) y,
      coordPartial 2 (fun z ↦ u z 0) y - coordPartial 0 (fun z ↦ u z 2) y,
      coordPartial 0 (fun z ↦ u z 1) y - coordPartial 1 (fun z ↦ u z 0) y]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact ((hc 2).coordPartial le_rfl 1).sub ((hc 1).coordPartial le_rfl 2)
    · exact ((hc 0).coordPartial le_rfl 2).sub ((hc 2).coordPartial le_rfl 0)
    · exact ((hc 1).coordPartial le_rfl 0).sub ((hc 0).coordPartial le_rfl 1)
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

private lemma laplacian_apply_coord {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    Δ f x i = ∑ k : Fin d, coordPartial k (coordPartial k (fun y ↦ f y i)) x := by
  rw [laplacian_eq_sum_coordPartial hf x]
  have hsum_apply : ∀ (s : Finset (Fin d))
      (g : Fin d → EuclideanSpace ℝ (Fin m)), (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd1 : DifferentiableAt ℝ (coordPartial k f) x :=
    (hf.coordPartial (m := 1) le_rfl k).differentiable one_ne_zero x
  rw [coordPartial_euclidean_apply hd1 k i]
  congr 1
  ext y
  exact coordPartial_euclidean_apply (hf.differentiable (by norm_num) y) k i

private lemma vorticity3D_laplacian {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D (Δ u) x = Δ (vorticity3D u) x := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 3 (fun y ↦ u y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hcomm3 : ∀ (j k i : Fin 3),
      coordPartial j (coordPartial k (coordPartial k (fun y ↦ u y i))) x =
        coordPartial k (coordPartial k (coordPartial j (fun y ↦ u y i))) x := fun j k i ↦ by
    have hc2_k : ContDiff ℝ 2 (coordPartial k (fun y ↦ u y i)) :=
      (hc i).coordPartial (by norm_num) k
    have h1 : coordPartial j (coordPartial k (coordPartial k (fun y ↦ u y i))) x =
        coordPartial k (coordPartial j (coordPartial k (fun y ↦ u y i))) x :=
      coordPartial_comm hc2_k j k x
    have hfun : coordPartial j (coordPartial k (fun y ↦ u y i)) =
        coordPartial k (coordPartial j (fun y ↦ u y i)) :=
      funext fun y ↦ coordPartial_comm ((hc i).of_le (by norm_num)) j k y
    rw [h1, hfun]
  have hdl : ∀ j i : Fin 3, coordPartial j (fun y ↦ Δ u y i) x =
      ∑ k : Fin 3, coordPartial k (coordPartial k (coordPartial j (fun y ↦ u y i))) x := by
    intro j i
    have hfun : (fun y ↦ Δ u y i) =
        fun y ↦ ∑ k : Fin 3, coordPartial k (coordPartial k (fun z ↦ u z i)) y :=
      funext fun y ↦ laplacian_apply_coord (hu.of_le (by norm_num)) y i
    rw [hfun]
    have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ
        (coordPartial k (coordPartial k (fun z ↦ u z i))) x := fun k _ ↦
      (((hc i).coordPartial (m := 2) (by norm_num) k).coordPartial
        (m := 1) le_rfl k).differentiable one_ne_zero x
    rw [coordPartial_finSum Finset.univ _ hdiff j]
    exact Finset.sum_congr rfl fun k _ ↦ hcomm3 j k i
  have hcd_v : ContDiff ℝ 2 (vorticity3D u) :=
    contDiff_vorticity3D (hu.of_le (by norm_num))
  have hdv : ∀ (f g : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      ∑ k : Fin 3, coordPartial k (coordPartial k (fun y ↦ f y - g y)) x =
        (∑ k : Fin 3, coordPartial k (coordPartial k f) x) -
          (∑ k : Fin 3, coordPartial k (coordPartial k g) x) := by
    intro f g hf hg
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfun : coordPartial k (fun y ↦ f y - g y) =
        fun y ↦ coordPartial k f y - coordPartial k g y := funext fun y ↦
      coordPartial_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) k
    rw [hfun]
    exact coordPartial_sub ((hf.coordPartial (by norm_num) k).differentiable one_ne_zero x)
      ((hg.coordPartial (by norm_num) k).differentiable one_ne_zero x) k
  ext i
  rw [laplacian_apply_coord hcd_v x i]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, hdl 1 2, hdl 2 1]
    have hfun : (fun y ↦ vorticity3D u y 0) = fun y ↦
        coordPartial 1 (fun z ↦ u z 2) y - coordPartial 2 (fun z ↦ u z 1) y :=
      funext fun y ↦ vorticity3D_apply_zero u y
    rw [hfun]
    exact (hdv _ _ ((hc 2).coordPartial (by norm_num) 1)
      ((hc 1).coordPartial (by norm_num) 2)).symm
  · rw [vorticity3D_apply_one, hdl 2 0, hdl 0 2]
    have hfun : (fun y ↦ vorticity3D u y 1) = fun y ↦
        coordPartial 2 (fun z ↦ u z 0) y - coordPartial 0 (fun z ↦ u z 2) y :=
      funext fun y ↦ vorticity3D_apply_one u y
    rw [hfun]
    exact (hdv _ _ ((hc 0).coordPartial (by norm_num) 2)
      ((hc 2).coordPartial (by norm_num) 0)).symm
  · rw [vorticity3D_apply_two, hdl 0 1, hdl 1 0]
    have hfun : (fun y ↦ vorticity3D u y 2) = fun y ↦
        coordPartial 0 (fun z ↦ u z 1) y - coordPartial 1 (fun z ↦ u z 0) y :=
      funext fun y ↦ vorticity3D_apply_two u y
    rw [hfun]
    exact (hdv _ _ ((hc 1).coordPartial (by norm_num) 0)
      ((hc 0).coordPartial (by norm_num) 1)).symm

private lemma directionalConvection_apply_coord_three
    (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    TauCeti.PDE.directionalConvection v w x i =
      ∑ k : Fin 3, v x k * coordPartial k (fun y ↦ w y i) x := by
  rw [TauCeti.PDE.directionalConvection_apply]
  have hv : v x = ∑ k : Fin 3, v x k • EuclideanSpace.single k (1 : ℝ) := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    conv_lhs => rw [← b.sum_repr (v x)]
    simp [b]
  conv_lhs => rw [hv, map_sum, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_smul, Fin.sum_univ_three]
  simp_rw [← coordPartial_apply, coordPartial_euclidean_apply hw]

private lemma vorticity3D_directionalConvection_self
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D (TauCeti.PDE.directionalConvection u u) x =
      TauCeti.PDE.directionalConvection u (vorticity3D u) x -
        TauCeti.PDE.directionalConvection (vorticity3D u) u x := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ u y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hconv_coord : ∀ (j i : Fin 3),
      coordPartial j (fun y ↦ TauCeti.PDE.directionalConvection u u y i) x =
        ∑ k : Fin 3, (coordPartial j (fun y ↦ u y k) x * coordPartial k (fun y ↦ u y i) x +
          u x k * coordPartial j (coordPartial k (fun y ↦ u y i)) x) := by
    intro j i
    have hfun : (fun y ↦ TauCeti.PDE.directionalConvection u u y i) =
        fun y ↦ ∑ k : Fin 3, u y k * coordPartial k (fun z ↦ u z i) y := funext fun y ↦
      directionalConvection_apply_coord_three u u (hu.differentiable (by norm_num) y) i
    rw [hfun]
    have hterm_d : ∀ k ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ
        (fun y ↦ u y k * coordPartial k (fun z ↦ u z i) y) x := fun k _ ↦
      ((hc k).differentiable (by norm_num) x).mul
        (((hc i).coordPartial (by norm_num) k).differentiable one_ne_zero x)
    rw [coordPartial_finSum Finset.univ _ hterm_d j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact coordPartial_mul ((hc k).differentiable (by norm_num) x)
      (((hc i).coordPartial (by norm_num) k).differentiable one_ne_zero x) j
  have hdivx : coordPartial 0 (fun y ↦ u y 0) x + coordPartial 1 (fun y ↦ u y 1) x +
      coordPartial 2 (fun y ↦ u y 2) x = 0 := by
    have h0 := hdiv x
    rw [pointwiseDiv_eq_sum_coordPartial (hu.differentiable (by norm_num) x),
      Fin.sum_univ_three] at h0
    linarith
  have hcd_v : ContDiff ℝ 1 (vorticity3D u) :=
    contDiff_vorticity3D (hu.of_le (by norm_num))
  have hd_u : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hd_v : DifferentiableAt ℝ (vorticity3D u) x := hcd_v.differentiable one_ne_zero x
  ext i
  rw [PiLp.sub_apply, directionalConvection_apply_coord_three u (vorticity3D u) hd_v i,
    directionalConvection_apply_coord_three (vorticity3D u) u hd_u i]
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [vorticity3D_apply_zero, hconv_coord 1 2, hconv_coord 2 1, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hs : ∀ k : Fin 3,
        coordPartial k (fun y ↦ vorticity3D u y 0) x =
          coordPartial k (coordPartial 1 (fun y ↦ u y 2)) x -
            coordPartial k (coordPartial 2 (fun y ↦ u y 1)) x := fun k ↦ by
      have hv0 : (fun y ↦ vorticity3D u y 0) =
          fun y ↦ coordPartial 1 (fun z ↦ u z 2) y - coordPartial 2 (fun z ↦ u z 1) y :=
        funext fun y ↦ vorticity3D_apply_zero u y
      rw [hv0]
      exact coordPartial_sub (((hc 2).coordPartial (by norm_num) 1).differentiable one_ne_zero x)
        (((hc 1).coordPartial (by norm_num) 2).differentiable one_ne_zero x) k
    simp_rw [hs, vorticity3D_apply_zero, vorticity3D_apply_one, vorticity3D_apply_two,
      coordPartial_comm (hc 2) 1 0 x, coordPartial_comm (hc 2) 1 2 x,
      coordPartial_comm (hc 1) 2 0 x, coordPartial_comm (hc 1) 2 1 x]
    linear_combination (coordPartial 1 (fun y ↦ u y 2) x -
      coordPartial 2 (fun y ↦ u y 1) x) * hdivx
  · rw [vorticity3D_apply_one, hconv_coord 2 0, hconv_coord 0 2, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hs : ∀ k : Fin 3,
        coordPartial k (fun y ↦ vorticity3D u y 1) x =
          coordPartial k (coordPartial 2 (fun y ↦ u y 0)) x -
            coordPartial k (coordPartial 0 (fun y ↦ u y 2)) x := fun k ↦ by
      have hv1 : (fun y ↦ vorticity3D u y 1) =
          fun y ↦ coordPartial 2 (fun z ↦ u z 0) y - coordPartial 0 (fun z ↦ u z 2) y :=
        funext fun y ↦ vorticity3D_apply_one u y
      rw [hv1]
      exact coordPartial_sub (((hc 0).coordPartial (by norm_num) 2).differentiable one_ne_zero x)
        (((hc 2).coordPartial (by norm_num) 0).differentiable one_ne_zero x) k
    simp_rw [hs, vorticity3D_apply_zero, vorticity3D_apply_one, vorticity3D_apply_two,
      coordPartial_comm (hc 0) 2 0 x, coordPartial_comm (hc 0) 2 1 x,
      coordPartial_comm (hc 2) 0 1 x, coordPartial_comm (hc 2) 0 2 x]
    linear_combination (coordPartial 2 (fun y ↦ u y 0) x -
      coordPartial 0 (fun y ↦ u y 2) x) * hdivx
  · rw [vorticity3D_apply_two, hconv_coord 0 1, hconv_coord 1 0, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hs : ∀ k : Fin 3,
        coordPartial k (fun y ↦ vorticity3D u y 2) x =
          coordPartial k (coordPartial 0 (fun y ↦ u y 1)) x -
            coordPartial k (coordPartial 1 (fun y ↦ u y 0)) x := fun k ↦ by
      have hv2 : (fun y ↦ vorticity3D u y 2) =
          fun y ↦ coordPartial 0 (fun z ↦ u z 1) y - coordPartial 1 (fun z ↦ u z 0) y :=
        funext fun y ↦ vorticity3D_apply_two u y
      rw [hv2]
      exact coordPartial_sub (((hc 1).coordPartial (by norm_num) 0).differentiable one_ne_zero x)
        (((hc 0).coordPartial (by norm_num) 1).differentiable one_ne_zero x) k
    simp_rw [hs, vorticity3D_apply_zero, vorticity3D_apply_one, vorticity3D_apply_two,
      coordPartial_comm (hc 1) 0 1 x, coordPartial_comm (hc 1) 0 2 x,
      coordPartial_comm (hc 0) 1 0 x, coordPartial_comm (hc 0) 1 2 x]
    linear_combination (coordPartial 0 (fun y ↦ u y 1) x -
      coordPartial 1 (fun y ↦ u y 0) x) * hdivx

private lemma IsPeriodicITTSolutionOn.contDiff_timeDerivVec {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    ContDiff ℝ ∞ (timeDerivVec u t) := by
  have hfun : timeDerivVec u t = fun y ↦
      P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y - P.Re_β • (‖u t y‖ ^ 2 • u t y) -
        TauCeti.PDE.directionalConvection (u t) (u t) y - ∇ (p t) y := funext fun y ↦ by
    have hpde := hsol.pde t ht y
    calc timeDerivVec u t y
        = (timeDerivVec u t y + TauCeti.PDE.directionalConvection (u t) (u t) y + ∇ (p t) y) -
            TauCeti.PDE.directionalConvection (u t) (u t) y - ∇ (p t) y := by abel
      _ = _ := by rw [hpde]
  rw [hfun]
  have hu := hsol.u_spatial_smooth t ht
  have hp := hsol.p_spatial_smooth t ht
  exact (((((hu.const_smul P.α₀).add
    ((contDiff_laplacian_infty hu).const_smul P.Re_ν⁻¹)).sub
    ((contDiff_cubic_infty hu).const_smul P.Re_β)).sub
    (contDiff_directionalConvection_infty hu hu)).sub
    (hp.gradient_right (by simp)))

private lemma IsPeriodicITTSolutionOn.isSpatiallyPeriodic_timeDerivVec {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    IsSpatiallyPeriodic 1 (timeDerivVec u t) := by
  intro x j
  rw [timeDerivVec_apply, timeDerivVec_apply]
  have hev : (fun τ ↦ u τ (x + (1 : ℝ) • EuclideanSpace.single j 1)) =ᶠ[𝓝 t]
      fun τ ↦ u τ x := by
    filter_upwards [hU.mem_nhds ht] with τ hτ
    exact hsol.u_periodic τ hτ x j
  exact hev.deriv_eq

private lemma IsPeriodicITTSolutionOn.timeDerivVec_vorticity3D {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 3 P U u p) {t : ℝ} (ht : t ∈ U)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timeDerivVec (fun τ ↦ vorticity3D (u τ)) t x = vorticity3D (timeDerivVec u t) x := by
  have hdt_cd : ContDiff ℝ ∞ (timeDerivVec u t) := hsol.contDiff_timeDerivVec ht
  have hder : ∀ (j i : Fin 3),
      HasDerivAt (fun τ ↦ coordPartial j (fun y ↦ u τ y i) x)
        (coordPartial j (fun y ↦ timeDerivVec u t y i) x) t := by
    intro j i
    have hd1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((hsol.u_time_diff 1 (fun _ ↦ j)).2 t ht x))
    have hev : (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘
        fun τ ↦ multiPartialDeriv (fun _ : Fin 1 ↦ j) (u τ) x) =ᶠ[𝓝 t]
        fun τ ↦ coordPartial j (fun y ↦ u τ y i) x := by
      filter_upwards [hU.mem_nhds ht] with τ hτ
      dsimp only [Function.comp_apply]
      rw [multiPartialDeriv_one]
      exact coordPartial_euclidean_apply
        ((hsol.u_spatial_smooth τ hτ).differentiable (by simp) x) j i
    have hd2 := hd1.congr_of_eventuallyEq hev.symm
    rw [multiPartialDeriv_one] at hd2
    change HasDerivAt (fun τ ↦ coordPartial j (fun y ↦ u τ y i) x)
      (coordPartial j (timeDerivVec u t) x i) t at hd2
    rwa [coordPartial_euclidean_apply (hdt_cd.differentiable (by simp) x) j i] at hd2
  have hpi : HasDerivAt (fun τ ↦ ![
      coordPartial 1 (fun y ↦ u τ y 2) x - coordPartial 2 (fun y ↦ u τ y 1) x,
      coordPartial 2 (fun y ↦ u τ y 0) x - coordPartial 0 (fun y ↦ u τ y 2) x,
      coordPartial 0 (fun y ↦ u τ y 1) x - coordPartial 1 (fun y ↦ u τ y 0) x])
      ![coordPartial 1 (fun y ↦ timeDerivVec u t y 2) x -
          coordPartial 2 (fun y ↦ timeDerivVec u t y 1) x,
        coordPartial 2 (fun y ↦ timeDerivVec u t y 0) x -
          coordPartial 0 (fun y ↦ timeDerivVec u t y 2) x,
        coordPartial 0 (fun y ↦ timeDerivVec u t y 1) x -
          coordPartial 1 (fun y ↦ timeDerivVec u t y 0) x] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hder 1 2).sub (hder 2 1)
    · exact (hder 2 0).sub (hder 0 2)
    · exact (hder 0 1).sub (hder 1 0)
  have hvec :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      t hpi
  have hfun : (fun τ ↦ vorticity3D (u τ) x) =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
        fun τ ↦ ![
          coordPartial 1 (fun y ↦ u τ y 2) x - coordPartial 2 (fun y ↦ u τ y 1) x,
          coordPartial 2 (fun y ↦ u τ y 0) x - coordPartial 0 (fun y ↦ u τ y 2) x,
          coordPartial 0 (fun y ↦ u τ y 1) x - coordPartial 1 (fun y ↦ u τ y 0) x] :=
    funext fun τ ↦ by
      ext i
      fin_cases i
      · exact vorticity3D_apply_zero (u τ) x
      · exact vorticity3D_apply_one (u τ) x
      · exact vorticity3D_apply_two (u τ) x
  have hrhs : ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
      ![coordPartial 1 (fun y ↦ timeDerivVec u t y 2) x -
          coordPartial 2 (fun y ↦ timeDerivVec u t y 1) x,
        coordPartial 2 (fun y ↦ timeDerivVec u t y 0) x -
          coordPartial 0 (fun y ↦ timeDerivVec u t y 2) x,
        coordPartial 0 (fun y ↦ timeDerivVec u t y 1) x -
          coordPartial 1 (fun y ↦ timeDerivVec u t y 0) x]) =
      vorticity3D (timeDerivVec u t) x := by
    ext i
    fin_cases i
    · exact (vorticity3D_apply_zero (timeDerivVec u t) x).symm
    · exact (vorticity3D_apply_one (timeDerivVec u t) x).symm
    · exact (vorticity3D_apply_two (timeDerivVec u t) x).symm
  rw [timeDerivVec_apply, hfun, hvec.deriv]
  exact hrhs

/-- Three-dimensional vorticity evolution equation with vortex stretching:
`(\partial_t + u \cdot \nabla) \omega = \alpha_0 \omega + \mathrm{Re}_\nu^{-1} \Delta \omega
+ (\omega \cdot \nabla) u - \mathrm{Re}_\beta \nabla \times (|u|^2 u)`. -/
theorem IsPeriodicITTSolutionOn.vorticity3D_evolution {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 3 P U u p) {t : ℝ} (ht : t ∈ U)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timeDerivVec (fun τ ↦ vorticity3D (u τ)) t x +
        TauCeti.PDE.directionalConvection (u t) (vorticity3D (u t)) x =
      P.α₀ • vorticity3D (u t) x + P.Re_ν⁻¹ • Δ (vorticity3D (u t)) x +
        TauCeti.PDE.directionalConvection (vorticity3D (u t)) (u t) x -
        P.Re_β • vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x := by
  have hu := hsol.u_spatial_smooth t ht
  have hp := hsol.p_spatial_smooth t ht
  have hdt := hsol.contDiff_timeDerivVec ht
  have hconv_cd := contDiff_directionalConvection_infty hu hu
  have hlap_cd := contDiff_laplacian_infty hu
  have hcub_cd := contDiff_cubic_infty hu
  have hgrad_cd := hp.gradient_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
  have heq_fn : (fun y ↦ timeDerivVec u t y +
        TauCeti.PDE.directionalConvection (u t) (u t) y + ∇ (p t) y) =
      fun y ↦ P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y -
        P.Re_β • (‖u t y‖ ^ 2 • u t y) := funext fun y ↦ hsol.pde t ht y
  have hcurl := congrArg (fun f ↦ vorticity3D f x) heq_fn
  have hlhs_add1 : DifferentiableAt ℝ
      (fun y ↦ timeDerivVec u t y + TauCeti.PDE.directionalConvection (u t) (u t) y) x :=
    (hdt.differentiable (by simp) x).add (hconv_cd.differentiable (by simp) x)
  have hrhs_add : DifferentiableAt ℝ
      (fun y ↦ P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y) x :=
    ((hu.const_smul P.α₀).differentiable (by simp) x).add
      ((hlap_cd.const_smul P.Re_ν⁻¹).differentiable (by simp) x)
  rw [vorticity3D_add hlhs_add1 (hgrad_cd.differentiable (by simp) x),
    vorticity3D_add (hdt.differentiable (by simp) x) (hconv_cd.differentiable (by simp) x),
    vorticity3D_gradient_eq_zero (hp.of_le (by simp)) x, add_zero,
    vorticity3D_sub hrhs_add ((hcub_cd.const_smul P.Re_β).differentiable (by simp) x),
    vorticity3D_add ((hu.const_smul P.α₀).differentiable (by simp) x)
      ((hlap_cd.const_smul P.Re_ν⁻¹).differentiable (by simp) x),
    vorticity3D_const_smul, vorticity3D_const_smul, vorticity3D_const_smul,
    vorticity3D_laplacian (hu.of_le (by simp)) x,
    vorticity3D_directionalConvection_self (hu.of_le (by simp)) (hsol.div_free t ht) x,
    ← hsol.timeDerivVec_vorticity3D hU ht x] at hcurl
  calc timeDerivVec (fun τ ↦ vorticity3D (u τ)) t x +
        TauCeti.PDE.directionalConvection (u t) (vorticity3D (u t)) x
      = (timeDerivVec (fun τ ↦ vorticity3D (u τ)) t x +
          (TauCeti.PDE.directionalConvection (u t) (vorticity3D (u t)) x -
            TauCeti.PDE.directionalConvection (vorticity3D (u t)) (u t) x)) +
          TauCeti.PDE.directionalConvection (vorticity3D (u t)) (u t) x := by abel
    _ = (P.α₀ • vorticity3D (u t) x + P.Re_ν⁻¹ • Δ (vorticity3D (u t)) x -
          P.Re_β • vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x) +
          TauCeti.PDE.directionalConvection (vorticity3D (u t)) (u t) x := by rw [hcurl]
    _ = P.α₀ • vorticity3D (u t) x + P.Re_ν⁻¹ • Δ (vorticity3D (u t)) x +
          TauCeti.PDE.directionalConvection (vorticity3D (u t)) (u t) x -
          P.Re_β • vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x := by abel

/-! ### 2. Stationary 3D Helical Counterexample Without `\mathcal{A}_0` -/

private lemma unitSobolevEnergy_two_helicalMode (k : ℤ) :
    unitSobolevEnergy 2 (helicalMode k) = (2 * Real.pi * (k : ℝ)) ^ 4 := by
  have h := setIntegral_norm_laplacian_sq_periodicBox (d := 3) (m := 3) zero_lt_one
    (isSpatiallyPeriodic_helicalMode k) ((contDiff_helicalMode k).of_le (by norm_num))
  rw [periodicBox_one, periodicSobolevEnergy_one] at h
  rw [← h]
  have hpt : ∀ x, ‖Δ (helicalMode k) x‖ ^ 2 = (2 * Real.pi * (k : ℝ)) ^ 4 := fun x ↦ by
    rw [laplacian_helicalMode, norm_smul, norm_helicalMode, mul_one, Real.norm_eq_abs,
      abs_neg, sq_abs]
    ring
  simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq 3, ENNReal.toReal_one,
    one_smul]

private lemma unitLpNorm_const_norm {d m : ℕ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ x, ‖f x‖ = c) :
    unitLpNorm p f = c := by
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  simp_rw [hf]
  simp only [setIntegral_const, Measure.real, volume_unitPeriodicBox_eq d, ENNReal.toReal_one,
    one_smul, ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma unitSupNorm_helical_const_smul (a : ℝ) (ha : 0 ≤ a) (k : ℤ) :
    unitSupNorm (fun x ↦ a • helicalMode k x) = a := by
  have hpt : ∀ x, ‖a • helicalMode k x‖ = a := fun x ↦ by
    rw [norm_smul, norm_helicalMode, mul_one, Real.norm_of_nonneg ha]
  refine le_antisymm (unitSupNorm_le fun x _ ↦ (hpt x).le) ?_
  have hc : Continuous (fun x ↦ a • helicalMode k x) :=
    (contDiff_helicalMode k).continuous.const_smul a
  simpa only [periodicSupNorm_one, hpt 0] using
    norm_le_periodicSupNorm_of_mem hc (zero_mem_unitPeriodicBox 3)

private lemma unitSobolevEnergy_const_smul {d m : ℕ} (c : ℝ) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    unitSobolevEnergy n (fun x ↦ c • f x) = c ^ 2 * unitSobolevEnergy n f := by
  rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, unitSobolevEnergy_def,
    periodicSobolevEnergy_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_periodicBox d 1) fun x _ ↦ ?_
  rw [iteratedGradHSNormSq_def, iteratedGradHSNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [multiPartialDeriv_const_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Stationary zero-mean 3D helical Beltrami counterexamples refuting the `\mathcal{A}_0`-omitted
`d = 3` bounds `\label{Q1a}`, and `\label{Q2c}` simultaneously for every `C` and
`m > 2`, even under `P.Re_β < P.Re_ν`, `1 \le P.α₀ * P.Re_ν`, zero spatial mean, and
`sobolevH 1 > 0`. -/
theorem not_limsup_timeAvg_threeDim_bounds_without_activityParam (C : ℝ) {m : ℝ} (hm : 2 < m) :
    ∃ (P : DimensionlessITT)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      P.Re_β < P.Re_ν ∧ 1 ≤ P.α₀ * P.Re_ν ∧
        IsPeriodicITTSolutionOn 3 P Set.univ u (fun _ _ ↦ 0) ∧
        (∀ t, IsPeriodicZeroMean 1 (u t)) ∧
        (∀ t, 0 < sobolevH 1 (u t)) ∧
        (∀ T > 0,
          C * P.α₀ * P.Re_ν ^ 2 < timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) ∧
          C * P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
            (P.α₀ * P.Re_ν ^ 2) ^ (9 * (m - 2) / (5 * (2 * m - 3))) <
            timeAvg T (fun t ↦ threeDimNormQ 0 m (u t)) ∧
          C * P.α₀ ^ (9 / 10 : ℝ) * P.activityParam ^ (1 / 5 : ℝ) * P.Re_ν ^ (9 / 5 : ℝ) <
            timeAvg T (fun t ↦ unitSupNorm (u t))) ∧
        C * P.α₀ * P.Re_ν ^ 2 <
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t))) Filter.atTop ∧
        C * P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
          (P.α₀ * P.Re_ν ^ 2) ^ (9 * (m - 2) / (5 * (2 * m - 3))) <
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 0 m (u t))) Filter.atTop ∧
        C * P.α₀ ^ (9 / 10 : ℝ) * P.activityParam ^ (1 / 5 : ℝ) * P.Re_ν ^ (9 / 5 : ℝ) <
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t))) Filter.atTop := by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCC' : C ≤ C' := le_max_left C 1
  let α₀ : ℝ := (2 * Real.pi) ^ 2 + 1
  have hα₀_pos : 0 < α₀ := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hm_pos : 0 < m := by linarith
  have hm2 : 0 < m - 2 := sub_pos.mpr hm
  have hden_pos : 0 < 2 * m - 3 := by linarith
  let K₁ : ℝ := C' * α₀ / (2 * Real.pi) ^ (4 / 3 : ℝ)
  have hK₁_pos : 0 < K₁ := div_pos (mul_pos hC' hα₀_pos) (Real.rpow_pos_of_pos h2pi_pos _)
  let R₁ : ℝ := K₁ ^ 3 + 1
  let K₂ : ℝ := C' * α₀ ^ ((11 * m - 12) / (5 * (2 * m - 3)))
  have hK₂_pos : 0 < K₂ := mul_pos hC' (Real.rpow_pos_of_pos hα₀_pos _)
  let δ₂ : ℝ := 3 * (m - 2) / (5 * (2 * m - 3))
  have hδ₂_pos : 0 < δ₂ := div_pos (mul_pos (by norm_num) hm2) (mul_pos (by norm_num) hden_pos)
  let R₂ : ℝ := K₂ ^ (1 / δ₂) + 1
  let K₃ : ℝ := C' * α₀ ^ (11 / 10 : ℝ)
  have hK₃_pos : 0 < K₃ := mul_pos hC' (Real.rpow_pos_of_pos hα₀_pos _)
  let R₃ : ℝ := K₃ ^ (10 / 3 : ℝ) + 1
  let R : ℝ := max 2 (max R₁ (max R₂ R₃)) + 1
  have hR2 : 2 < R := by dsimp only [R]; linarith [le_max_left (2 : ℝ) (max R₁ (max R₂ R₃))]
  have hR_pos : 0 < R := by linarith
  have hRR₁ : R₁ < R := by
    dsimp only [R]
    linarith [le_max_left R₁ (max R₂ R₃) |>.trans (le_max_right (2 : ℝ) _)]
  have hRR₂ : R₂ < R := by
    dsimp only [R]
    linarith [(le_max_left R₂ R₃).trans (le_max_right R₁ _) |>.trans (le_max_right (2 : ℝ) _)]
  have hRR₃ : R₃ < R := by
    dsimp only [R]
    linarith [(le_max_right R₂ R₃).trans (le_max_right R₁ _) |>.trans (le_max_right (2 : ℝ) _)]
  let P : DimensionlessITT :=
    { α₀ := α₀
      Re_ν := 1
      Re_β := R⁻¹
      α₀_pos := hα₀_pos
      Re_ν_pos := zero_lt_one
      Re_β_pos := inv_pos.mpr hR_pos }
  let u := stationaryHelicalVelocity P 1
  have hk : (2 * Real.pi * ((1 : ℤ) : ℝ)) ^ 2 / P.Re_ν < P.α₀ := by
    dsimp only [P, α₀]
    simp only [Int.cast_one, mul_one, div_one]
    linarith
  have hamp_sq : (P.α₀ - (2 * Real.pi * ((1 : ℤ) : ℝ)) ^ 2 / P.Re_ν) / P.Re_β = R := by
    dsimp only [P, α₀]
    simp only [Int.cast_one, mul_one, div_one, add_sub_cancel_left, div_inv_eq_mul, one_mul]
  have hu_eq : ∀ t x, u t x = Real.sqrt R • helicalMode 1 x := fun t x ↦ by
    simp only [u, stationaryHelicalVelocity_apply, hamp_sq]
  have hH1 : ∀ t, sobolevH 1 (u t) = R * (2 * Real.pi) ^ 2 := fun t ↦ by
    have hfun : u t = fun x ↦ Real.sqrt R • helicalMode 1 x := funext (hu_eq t)
    rw [sobolevH_apply, hfun, unitSobolevEnergy_const_smul, Real.sq_sqrt hR_pos.le,
      unitSobolevEnergy_one_helicalMode]
    simp
  have hH2 : ∀ t, sobolevH 2 (u t) = R * (2 * Real.pi) ^ 4 := fun t ↦ by
    have hfun : u t = fun x ↦ Real.sqrt R • helicalMode 1 x := funext (hu_eq t)
    rw [sobolevH_apply, hfun, unitSobolevEnergy_const_smul, Real.sq_sqrt hR_pos.le,
      unitSobolevEnergy_two_helicalMode]
    simp
  have hQ21 : ∀ t, threeDimNormQ 2 1 (u t) = (2 * Real.pi) ^ (4 / 3 : ℝ) * R ^ (1 / 3 : ℝ) :=
    fun t ↦ by
      rw [threeDimNormQ_two_one, hH2 t, Real.mul_rpow hR_pos.le (by positivity),
        ← Real.rpow_natCast (2 * Real.pi) 4, ← Real.rpow_mul h2pi_pos.le]
      norm_num
      ring
  have hQ0m : ∀ t, threeDimNormQ 0 m (u t) = R ^ (m / (2 * m - 3)) := fun t ↦ by
    have hnorm : ∀ x, ‖u t x‖ = Real.sqrt R := fun x ↦ by
      rw [hu_eq t x, norm_smul, norm_helicalMode, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg R)]
    rw [threeDimNormQ_zero_eq,
      unitLpNorm_const_norm (mul_pos zero_lt_two hm_pos) (Real.sqrt_nonneg R) hnorm,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le]
    congr 1
    field_simp
  have hSup : ∀ t, unitSupNorm (u t) = R ^ (1 / 2 : ℝ) := fun t ↦ by
    have hfun : u t = fun x ↦ Real.sqrt R • helicalMode 1 x := funext (hu_eq t)
    rw [hfun, unitSupNorm_helical_const_smul (Real.sqrt R) (Real.sqrt_nonneg R) 1,
      Real.sqrt_eq_rpow]
  have hA0 : P.activityParam = α₀ * R := by
    rw [DimensionlessITT.activityParam_def]
    dsimp only [P]
    rw [div_inv_eq_mul]
  let V₁ : ℝ := (2 * Real.pi) ^ (4 / 3 : ℝ) * R ^ (1 / 3 : ℝ)
  let V₂ : ℝ := R ^ (m / (2 * m - 3))
  let V₃ : ℝ := R ^ (1 / 2 : ℝ)
  have hV₁_gt : C * P.α₀ * P.Re_ν ^ 2 < V₁ := by
    have hC_le : C * P.α₀ * P.Re_ν ^ 2 ≤ C' * α₀ := by
      dsimp only [P]
      rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right hCC' hα₀_pos.le
    have hpow : K₁ < R ^ (1 / 3 : ℝ) := by
      have h1 : K₁ ^ 3 < R := by dsimp only [R₁] at hRR₁; linarith
      have h2 := Real.rpow_lt_rpow (pow_nonneg hK₁_pos.le 3) h1 (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast K₁ 3, ← Real.rpow_mul hK₁_pos.le,
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h2
    have hmul : K₁ * (2 * Real.pi) ^ (4 / 3 : ℝ) < R ^ (1 / 3 : ℝ) * (2 * Real.pi) ^ (4 / 3 : ℝ) :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos h2pi_pos _)
    have hKl : K₁ * (2 * Real.pi) ^ (4 / 3 : ℝ) = C' * α₀ :=
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos h2pi_pos _).ne'
    dsimp only [V₁]
    linarith
  have hV₂_gt : C * P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
      (P.α₀ * P.Re_ν ^ 2) ^ (9 * (m - 2) / (5 * (2 * m - 3))) < V₂ := by
    let p₁ : ℝ := 2 * (m + 3) / (5 * (2 * m - 3))
    let p₂ : ℝ := 9 * (m - 2) / (5 * (2 * m - 3))
    have hC_le : C * P.activityParam ^ p₁ * (P.α₀ * P.Re_ν ^ 2) ^ p₂ ≤
        K₂ * R ^ p₁ := by
      have hpa : P.activityParam ^ p₁ * (P.α₀ * P.Re_ν ^ 2) ^ p₂ =
          α₀ ^ ((11 * m - 12) / (5 * (2 * m - 3))) * R ^ p₁ := by
        rw [hA0, Real.mul_rpow hα₀_pos.le hR_pos.le]
        have hnu : P.α₀ * P.Re_ν ^ 2 = α₀ := by dsimp only [P]; ring
        rw [hnu]
        have hexp : p₁ + p₂ = (11 * m - 12) / (5 * (2 * m - 3)) := by
          dsimp only [p₁, p₂]
          field_simp
          ring
        calc α₀ ^ p₁ * R ^ p₁ * α₀ ^ p₂
            = (α₀ ^ p₁ * α₀ ^ p₂) * R ^ p₁ := by ring
          _ = α₀ ^ (p₁ + p₂) * R ^ p₁ := by rw [← Real.rpow_add hα₀_pos]
          _ = α₀ ^ ((11 * m - 12) / (5 * (2 * m - 3))) * R ^ p₁ := by rw [hexp]
      calc C * P.activityParam ^ p₁ * (P.α₀ * P.Re_ν ^ 2) ^ p₂
          = C * (P.activityParam ^ p₁ * (P.α₀ * P.Re_ν ^ 2) ^ p₂) := by ring
        _ = C * (α₀ ^ ((11 * m - 12) / (5 * (2 * m - 3))) * R ^ p₁) := by rw [hpa]
        _ ≤ C' * (α₀ ^ ((11 * m - 12) / (5 * (2 * m - 3))) * R ^ p₁) := by
          gcongr
        _ = K₂ * R ^ p₁ := by dsimp only [K₂]; ring
    have hpow : K₂ < R ^ δ₂ := by
      have h1 : K₂ ^ (1 / δ₂) < R := by dsimp only [R₂] at hRR₂; linarith
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hK₂_pos.le _) h1 hδ₂_pos
      rwa [← Real.rpow_mul hK₂_pos.le, one_div_mul_cancel hδ₂_pos.ne',
        Real.rpow_one] at h2
    have hmul : K₂ * R ^ p₁ < R ^ δ₂ * R ^ p₁ :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hR_pos _)
    have hRexp : R ^ δ₂ * R ^ p₁ = V₂ := by
      dsimp only [V₂]
      rw [← Real.rpow_add hR_pos]
      congr 1
      dsimp only [δ₂, p₁]
      field_simp
      ring
    calc C * P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
          (P.α₀ * P.Re_ν ^ 2) ^ (9 * (m - 2) / (5 * (2 * m - 3)))
        ≤ K₂ * R ^ p₁ := hC_le
      _ < R ^ δ₂ * R ^ p₁ := hmul
      _ = V₂ := hRexp
  have hV₃_gt : C * P.α₀ ^ (9 / 10 : ℝ) * P.activityParam ^ (1 / 5 : ℝ) *
      P.Re_ν ^ (9 / 5 : ℝ) < V₃ := by
    have hpow : K₃ < R ^ (3 / 10 : ℝ) := by
      have h1 : K₃ ^ (10 / 3 : ℝ) < R := by dsimp only [R₃] at hRR₃; linarith
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hK₃_pos.le _) h1
        (by norm_num : (0 : ℝ) < 3 / 10)
      rwa [← Real.rpow_mul hK₃_pos.le, show (10 / 3 : ℝ) * (3 / 10) = 1 by norm_num,
        Real.rpow_one] at h2
    have hmul : K₃ * R ^ (1 / 5 : ℝ) < R ^ (3 / 10 : ℝ) * R ^ (1 / 5 : ℝ) :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hR_pos _)
    have hRhalf : R ^ (3 / 10 : ℝ) * R ^ (1 / 5 : ℝ) = V₃ := by
      dsimp only [V₃]
      rw [← Real.rpow_add hR_pos]
      norm_num
    have hC_le : C * P.α₀ ^ (9 / 10 : ℝ) * P.activityParam ^ (1 / 5 : ℝ) *
        P.Re_ν ^ (9 / 5 : ℝ) ≤ K₃ * R ^ (1 / 5 : ℝ) := by
      rw [hA0, Real.mul_rpow hα₀_pos.le hR_pos.le]
      have hnu : P.Re_ν ^ (9 / 5 : ℝ) = 1 := by dsimp only [P]; simp
      rw [hnu, mul_one]
      have hα_prod : P.α₀ ^ (9 / 10 : ℝ) * α₀ ^ (1 / 5 : ℝ) = α₀ ^ (11 / 10 : ℝ) := by
        change α₀ ^ (9 / 10 : ℝ) * α₀ ^ (1 / 5 : ℝ) = _
        rw [← Real.rpow_add hα₀_pos]
        norm_num
      calc C * P.α₀ ^ (9 / 10 : ℝ) * (α₀ ^ (1 / 5 : ℝ) * R ^ (1 / 5 : ℝ))
          = C * (P.α₀ ^ (9 / 10 : ℝ) * α₀ ^ (1 / 5 : ℝ)) * R ^ (1 / 5 : ℝ) := by ring
        _ = C * α₀ ^ (11 / 10 : ℝ) * R ^ (1 / 5 : ℝ) := by rw [hα_prod]
        _ ≤ C' * α₀ ^ (11 / 10 : ℝ) * R ^ (1 / 5 : ℝ) := by
          gcongr
    linarith
  refine ⟨P, u, ?_, ?_, isPeriodicITTSolutionOn_stationaryHelicalVelocity P 1 hk,
    fun t ↦ isPeriodicZeroMean_stationaryHelicalVelocity P (by decide) t,
    fun t ↦ ?_, fun T hT ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [P]
    rw [inv_lt_one_iff₀]
    right
    linarith
  · dsimp only [P, α₀]
    linarith [sq_nonneg (2 * Real.pi)]
  · rw [hH1 t]
    positivity
  · have havg1 : timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) = V₁ := by
      simp_rw [hQ21]; exact timeAvg_const hT.ne' V₁
    have havg2 : timeAvg T (fun t ↦ threeDimNormQ 0 m (u t)) = V₂ := by
      simp_rw [hQ0m]; exact timeAvg_const hT.ne' V₂
    have havg3 : timeAvg T (fun t ↦ unitSupNorm (u t)) = V₃ := by
      simp_rw [hSup]; exact timeAvg_const hT.ne' V₃
    rw [havg1, havg2, havg3]
    exact ⟨hV₁_gt, hV₂_gt, hV₃_gt⟩
  · have hev : ∀ᶠ T in Filter.atTop, timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) = V₁ :=
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        simp_rw [hQ21]; exact timeAvg_const hT.ne' V₁
    rwa [(tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq]
  · have hev : ∀ᶠ T in Filter.atTop, timeAvg T (fun t ↦ threeDimNormQ 0 m (u t)) = V₂ :=
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        simp_rw [hQ0m]; exact timeAvg_const hT.ne' V₂
    rwa [(tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq]
  · have hev : ∀ᶠ T in Filter.atTop, timeAvg T (fun t ↦ unitSupNorm (u t)) = V₃ :=
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        simp_rw [hSup]; exact timeAvg_const hT.ne' V₃
    rwa [(tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq]

end Papers.arxiv_2206_00414

end
